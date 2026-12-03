import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0275B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal)))⟩] (.branch (1,1) .done (.branch (0,0) .done (.branch (2,1) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]

def boxR00RL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]

def boxR00RLL : Box := [(56593902016227524,61310060517579817),(198078657056796327,205152894808824767),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLL : native3View.lookup (275,65,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(275,65,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,61310060517579817),(205152894808824767,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00RLR : native3View.lookup (275,65,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(275,65,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 1 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (275,65,0,0) = some boxR00 := by native_decide
end FifthStrict.CloudMiddle.Native3P0275B000
