import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0609B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00LL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR00LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR00LRL : native3View.lookup (609,1130,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1130,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (609,1130,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨22092230353336320,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨49965363684591616,[0, 2, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR01RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (609,1134,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1134,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (609,1134,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1134,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (609,1134,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (609,1139,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1139,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (609,1139,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨18441150252826368,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40533380606163200,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13083063178938368,[0, 2, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨18441150252826368,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40533380606163200,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13083063178938368,[0, 2, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR03RRL : native3View.lookup (609,1140,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1140,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (609,1140,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1140,1,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (609,1140,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨18441150252826368,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40533380606163200,[0, 2, 7, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13083063178938368,[0, 2, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done (.branch (0,1) .done .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 5 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (609,1140,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

def boxR05RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRL : native3View.lookup (609,1145,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1145,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (609,1145,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1145,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (609,1145,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (609,1149,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1149,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (609,1149,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1149,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (609,1149,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,14148475504056880),(5439393586742556,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done .done)) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (609,1149,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (609,1153,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1153,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (609,1153,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (609,1153,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1153,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (609,1153,2,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1153,2,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (609,1153,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (609,1154,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1154,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (609,1154,1,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1154,1,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (609,1154,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) (.branch (0,1) .done .done) .done) .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RLL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR11RLL : native3View.lookup (609,1159,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1159,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11RLR : native3View.lookup (609,1159,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1159,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR11RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR11RRR : native3View.lookup (609,1159,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1159,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (609,1159,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR12RLL : native3View.lookup (609,1162,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1162,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RLR : native3View.lookup (609,1162,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1162,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR12RRR : native3View.lookup (609,1162,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1162,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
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

theorem source_R12 : hybridView.lookup (609,1162,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,0)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR13RLL : native3View.lookup (609,1163,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1163,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RLR : native3View.lookup (609,1163,1,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1163,1,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-2152720621883098,0)]

theorem exactR13RRR : native3View.lookup (609,1163,2,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1163,2,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (609,1163,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (609,1167,0,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1167,0,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (609,1167,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1167,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (609,1167,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1167,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (609,1167,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR15RLR : native3View.lookup (609,1173,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(609,1173,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 7 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (609,1173,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0609B009
