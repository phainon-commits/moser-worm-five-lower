import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0593B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR00L : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨55441083919016192,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16616510118911744,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RL : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR00RLL : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR00RLL : native3View.lookup (593,787,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,787,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

theorem exactR00RLR : native3View.lookup (593,787,1,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,787,1,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨55441083919016192,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16616510118911744,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (593,787,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨55441083919016192,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16616510118911744,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (593,787,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,787,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(334257733783343802,336026293221350912),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨55441083919016192,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16616510118911744,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (593,787,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]

def boxR02L : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR02LL : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR02LRL : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR02LRR : native3View.lookup (593,788,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,788,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,58951981266903670),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done .done) .done)))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (593,788,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03L : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR03LRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (593,791,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,791,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 8 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (593,791,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (593,791,1,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,791,1,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LRL : native3View.lookup (593,791,2,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,791,2,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (593,791,3,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,791,3,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (593,791,4,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,791,4,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (593,791,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR05L : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨48376307336316160,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23681286701611776,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (593,792,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨48376307336316160,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23681286701611776,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (593,792,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,792,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨48376307336316160,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨23681286701611776,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (593,792,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,792,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (593,792,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR07RL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLL : native3View.lookup (593,794,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,794,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (593,794,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,794,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (593,794,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR08LL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR08LLL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08LLL : native3View.lookup (593,794,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,794,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (593,794,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def boxR09LRL : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,1768559438007110),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(1768559438007110,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨22289378659854592,[5, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14089747539478528,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16847387282760192,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨11442061472867584,[10, 1, 11, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7389019082967040,[10, 1, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(336910572940354467,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (593,795,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨61743721046422528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10313872991505408,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10LLR : native3View.lookup (593,802,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,802,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨61743721046422528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10313872991505408,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RLR : native3View.lookup (593,802,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,802,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR10RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨61743721046422528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10313872991505408,[2, 1, 4, 5, 0, 6]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR10RRR : native3View.lookup (593,802,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,802,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (593,802,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨31499758647610624,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17760832471620096,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨384801679815168,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22412201238882048,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨31499758647610624,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17760832471620096,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨384801679815168,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22412201238882048,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR11RRL : native3View.lookup (593,803,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,803,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨31499758647610624,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨17760832471620096,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨384801679815168,[7, 1, 4, 5, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨22412201238882048,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (593,803,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LL : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨58046565682532352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14011028355395584,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12LRL : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12LRL : native3View.lookup (593,809,1,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,809,1,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 7 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RL : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-4079545190056918),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨58046565682532352,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨14011028355395584,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR12RRL : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR12RRL : native3View.lookup (593,809,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,809,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(63668139768255964,66026219018932111),(336910572940354467,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 7 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (593,809,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR13L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨2103425095785472,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12792783335479808,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26323478766290432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨30837906840372224,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR13LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR13LRL : native3View.lookup (593,811,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,811,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR13LRR : native3View.lookup (593,811,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(593,811,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨2103425095785472,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨12792783335479808,[7, 1, 11, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26323478766290432,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨30837906840372224,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (593,811,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR14L : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR14RL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(0,3537118876014220),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,2719696793371278),(-5919981710178518,-5381801554707744),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨26192703132888064,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21964880907670528,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨18287710515578624,[5, 0, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2145523636625920,[2, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3466775845164800,[8, 5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (593,814,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨10142328655780608,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16776026281514240,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25229889709155328,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19909349391477760,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,14148475504056880),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨10142328655780608,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16776026281514240,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25229889709155328,[6, 2, 7, 10, 1, 11, 8, 4, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19909349391477760,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(10611356628042660,14148475504056880),(0,1359848396685639),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩] .done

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

theorem source_R15 : hybridView.lookup (593,817,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0593B021
