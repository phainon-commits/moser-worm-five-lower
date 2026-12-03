import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0577B031
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00LLL : native3View.lookup (577,716,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00LLR : native3View.lookup (577,716,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 0 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (577,716,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (0,0) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 0 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RLL : native3View.lookup (577,716,4,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,4,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR00RLR : native3View.lookup (577,716,5,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,5,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 0 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR00RRL : native3View.lookup (577,716,6,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,6,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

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

theorem source_R00 : hybridView.lookup (577,716,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-5439393586742557,-4079545190056918),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR01RLL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RLL : native3View.lookup (577,716,7,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,7,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR01RLR : native3View.lookup (577,716,8,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,8,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 0 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (577,716,9,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,9,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR01RRR : native3View.lookup (577,716,10,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,716,10,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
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

theorem source_R01 : hybridView.lookup (577,716,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-4305441243766195,-3767261088295421),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨17916643119995904,[3, 5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨22109094221978624,[6, 2, 7, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5424221250228224,[5, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10135272852051712,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3011499863600128,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨10621083652441344,[9, 2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2839779077632000,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done .done))

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (577,717,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨23483800741494016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22969126006364928,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18375523419521280,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7229143870547712,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) .done .done)) .done) .done)) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨23483800741494016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22969126006364928,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18375523419521280,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7229143870547712,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)) .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(63668139768255964,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LRR : native3View.lookup (577,719,0,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,719,0,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨23483800741494016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨22969126006364928,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18375523419521280,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7229143870547712,[6, 2, 7, 1, 11, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (577,719,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR04LLR : native3View.lookup (577,723,0,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,0,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (577,723,1,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,1,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (577,723,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR05LLR : native3View.lookup (577,723,2,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,2,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR05LRR : native3View.lookup (577,723,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR05RLR : native3View.lookup (577,723,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR05RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR05RRR : native3View.lookup (577,723,5,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,5,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (577,723,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (577,723,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR06RLR : native3View.lookup (577,723,7,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,7,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR06RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR06RRR : native3View.lookup (577,723,8,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,8,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (577,723,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (577,723,9,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,9,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR07RLR : native3View.lookup (577,723,10,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,10,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR07RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR07RRR : native3View.lookup (577,723,11,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,11,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (577,723,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR08LLL : native3View.lookup (577,723,12,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,12,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR08LRL : native3View.lookup (577,723,13,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,13,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR08RLL : native3View.lookup (577,723,14,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,14,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR08RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR08RRL : native3View.lookup (577,723,15,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,15,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (577,723,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR09LLL : native3View.lookup (577,723,16,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,16,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR09LRL : native3View.lookup (577,723,17,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,17,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR09RLL : native3View.lookup (577,723,18,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,18,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR09RRL : native3View.lookup (577,723,19,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,723,19,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (577,723,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (577,724,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR10RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (577,724,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (577,724,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (577,724,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR11RLR : native3View.lookup (577,724,3,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,3,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 8 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR11RRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR11RRR : native3View.lookup (577,724,4,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,4,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (577,724,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (577,724,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR12RLR : native3View.lookup (577,724,6,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,6,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-2152720621883098,-1614540466412324)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1614540466412324,-1076360310941549)]

theorem exactR12RRR : native3View.lookup (577,724,7,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,7,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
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

theorem source_R12 : hybridView.lookup (577,724,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR13LLR : native3View.lookup (577,724,8,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,8,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13RLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR13RLR : native3View.lookup (577,724,9,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,9,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1076360310941549)]

def boxR13RRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-2152720621883098,-1614540466412324)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(5305678314021330,7074237752028440),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1614540466412324,-1076360310941549)]

theorem exactR13RRR : native3View.lookup (577,724,10,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,10,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (577,724,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14LLL : native3View.lookup (577,724,11,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,11,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14LRL : native3View.lookup (577,724,12,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,12,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14RLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14RLL : native3View.lookup (577,724,13,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,13,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done))))

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (577,724,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15L : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15LL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15LLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR15LLL : native3View.lookup (577,724,14,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,14,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR15LRL : native3View.lookup (577,724,15,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,15,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(0,679924198342819),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15RL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15RLL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR15RLL : native3View.lookup (577,724,16,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,16,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2719696793371279,-2039772595028460),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,0)]

def boxR15RRL : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-1076360310941549,-538180155470775)]

theorem exactR15RRL : native3View.lookup (577,724,17,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,724,17,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,63668139768255964),(336910572940354467,337794852659358022),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-4036351166030808),(-2039772595028460,-1359848396685640),(-5650891632443131,-5381801554707744),(-679924198342820,0),(-538180155470775,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (577,724,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0577B031
