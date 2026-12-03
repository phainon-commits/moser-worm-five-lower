import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨3895741340392192,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7744678365339392,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12379285060061696,[6, 1, 11, 8, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13519406771563520,[6, 1, 7, 8, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13118632940138240,[0, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9279682836450304,[8, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12120166723982592,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00RL : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR00RLL : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨3895741340392192,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7744678365339392,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12379285060061696,[6, 1, 11, 8, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13519406771563520,[6, 1, 7, 8, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13118632940138240,[0, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9279682836450304,[8, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12120166723982592,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(2358079250676146,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨3895741340392192,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7744678365339392,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12379285060061696,[6, 1, 11, 8, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13519406771563520,[6, 1, 7, 8, 12, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13118632940138240,[0, 6, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9279682836450304,[8, 0, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨12120166723982592,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (2,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done)))

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (783,1658,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 8]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (783,1664,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1664,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (783,1664,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1664,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1664,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,1664,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (783,1672,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03LRR : native3View.lookup (783,1672,1,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,1,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR03RRL : native3View.lookup (783,1672,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR03RRR : native3View.lookup (783,1672,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,1672,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (783,1672,4,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,4,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRR : native3View.lookup (783,1672,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,5,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04RRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,1672,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05LRL : native3View.lookup (783,1672,6,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,6,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨17548616795704320,[0, 2, 6, 1, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8926832625506048,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨15526648609084416,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨30055496007633152,[0, 2, 6, 1, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR05RRL : native3View.lookup (783,1672,7,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1672,7,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,1672,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(432412782592738411,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(432412782592738411,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,4716158501352293),(432412782592738411,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨36028797018963456,[0, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨36028797018964480,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1684,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 4, 12, 9]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1688,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨65502896521402880,[0, 2, 6, 1, 4]⟩,.terminal⟩,⟨⟨6554697516525056,[0, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RLR : native3View.lookup (783,1688,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1688,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1688,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨5892466558278912,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨4739942554613248,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11152740543292672,[6, 10, 1, 7, 4, 8, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26105192180694016,[12, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2187602594704640,[6, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21979649606344448,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨5892466558278912,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨4739942554613248,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11152740543292672,[6, 10, 1, 7, 4, 8, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26105192180694016,[12, 9, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2187602594704640,[6, 10, 1, 11, 8, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21979649606344448,[0, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,0) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)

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

theorem source_R09 : hybridView.lookup (783,1689,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 6, 10, 1, 4]⟩,(.cut 3 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (2,3) .done .done))

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,1692,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR11L : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11LL : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (783,1692,0,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1692,0,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(7074237752028440,9432317002704587),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (783,1692,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12LRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (783,1695,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (783,1695,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (783,1695,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (783,1695,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (783,1695,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRR : native3View.lookup (783,1695,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1695,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR13LRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR13LRL : native3View.lookup (783,1695,6,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,6,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,1695,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRL : native3View.lookup (783,1695,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR14LRR : native3View.lookup (783,1695,8,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,8,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (783,1695,9,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,9,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (783,1695,10,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,10,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (783,1695,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LRL : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LRL : native3View.lookup (783,1695,11,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,11,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LRR : native3View.lookup (783,1695,12,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1695,12,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 5 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,1695,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B011
