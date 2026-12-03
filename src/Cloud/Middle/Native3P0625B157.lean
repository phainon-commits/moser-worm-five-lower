import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B157
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨27396408000164864,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5101630247014144,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨10911264502207488,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10512701637595648,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12724509819260672,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 3 9 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5411079831685120,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,0) .done .done) .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,6632,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) (.branch (1,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (625,6634,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6634,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (625,6634,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6634,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (625,6634,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6634,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (625,6634,3,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6634,3,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (625,6634,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨39831744507953152,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12180033283297280,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8407661055434496,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5182867580060672,[10, 1, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3970646134411776,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2484641476770560,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR02RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR02RLL : native3View.lookup (625,6635,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6635,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR02RLR : native3View.lookup (625,6635,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6635,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-6458161865649292,-5919981710178518),(2719696793371278,3399620991714097),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨39831744507953152,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12180033283297280,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8407661055434496,[1, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5182867580060672,[10, 1, 4, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3970646134411776,[10, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2484641476770560,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,6635,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,6638,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR04LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (625,6638,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 8 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR04RLL : native3View.lookup (625,6638,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,6638,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR05LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05LLL : native3View.lookup (625,6638,2,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,2,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (625,6638,3,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,3,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05LRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05LRL : native3View.lookup (625,6638,4,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,4,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (625,6638,5,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,5,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR05RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR05RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR05RLL : native3View.lookup (625,6638,6,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,6,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR05RLR : native3View.lookup (625,6638,7,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,7,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR05RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR05RRL : native3View.lookup (625,6638,8,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,8,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR05RRR : native3View.lookup (625,6638,9,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6638,9,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,6638,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06LLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR06RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def boxR06RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(3399620991714097,4079545190056917),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨4285462064387840,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨19267258928787968,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨3822473619188480,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨20336638663662080,[11, 5, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4637485264130560,[2, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5694956132931072,[1, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨14013319364839936,[12, 0, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done))) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,6638,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,6640,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]

def boxR08RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR08RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR08RLL : native3View.lookup (625,6640,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6640,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR08RLR : native3View.lookup (625,6640,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6640,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR08RRL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR08RRL : native3View.lookup (625,6640,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6640,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR08RRR : native3View.lookup (625,6640,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6640,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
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

theorem source_R08 : hybridView.lookup (625,6640,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨25357039409735168,[2, 1, 8, 4, 5, 0]⟩,.terminal⟩,⟨⟨17622494643891200,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨29078059984301568,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR09LRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(58951981266903670,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,6641,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (0,3) .done (.branch (2,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,6641,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (625,6642,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (625,6642,3,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,3,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (625,6642,4,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,4,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR11RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR11RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR11RLL : native3View.lookup (625,6642,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 2 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,6642,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (625,6642,6,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,6,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (625,6642,7,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,7,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (625,6642,8,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,8,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR12LRR : native3View.lookup (625,6642,9,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,9,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR12RLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR12RLL : native3View.lookup (625,6642,10,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,10,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR12RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4419507289228326),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (625,6642,11,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6642,11,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,6642,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (625,6644,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 2 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR13LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (625,6644,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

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

def boxR13R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR13RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,6644,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (625,6644,2,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,2,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LLR : native3View.lookup (625,6644,3,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,3,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (625,6644,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (625,6644,5,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6644,5,0),boxR14LRR,exactR14LRR,hit⟩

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

def boxR14R : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR14RL : Box := [(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def boxR14RRL : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 12]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,6644,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,0)]

def boxR15L : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (625,6645,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6645,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR15LRL : native3View.lookup (625,6645,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,6645,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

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

def boxR15R : Box := [(63668139768255964,64847179393594037),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def boxR15RL : Box := [(63668139768255964,64847179393594037),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(63668139768255964,64847179393594037),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(4079545190056917,4759469388399736),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-1076360310941549,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 1 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,6645,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B157
