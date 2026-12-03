import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B195
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00L : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00LL : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR00LLL : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨36848167546143744,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨35209426491784192,[1, 3, 5, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,3) (.branch (2,1) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR00LLR : native3View.lookup (513,9624,16,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9624,16,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR00RL : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,61899580330248853),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,9624,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(0,1768559438007110),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR01RRL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR01RRL : native3View.lookup (513,9625,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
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

theorem source_R01 : hybridView.lookup (513,9625,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02L : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LLL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (513,9625,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LRL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR02LRL : native3View.lookup (513,9625,2,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,2,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LRR : native3View.lookup (513,9625,3,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,3,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 7 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RLL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR02RLL : native3View.lookup (513,9625,4,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,4,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RLR : native3View.lookup (513,9625,5,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,5,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RRL : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (513,9625,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (513,9625,7,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,7,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,9625,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03L : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LLL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR03LLL : native3View.lookup (513,9625,8,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,8,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (513,9625,9,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,9,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03LRL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR03LRL : native3View.lookup (513,9625,10,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,10,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03LRR : native3View.lookup (513,9625,11,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,11,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR03RRL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (513,9625,12,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9625,12,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,9625,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04L : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61899580330248853,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,9625,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05L : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05RL : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(61899580330248853,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-679924198342820,0),(-1076360310941549,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (513,9625,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 6, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR06LRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR06LRL : native3View.lookup (513,9626,0,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9626,0,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR06LRR : native3View.lookup (513,9626,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9626,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 7 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,9626,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(0,1768559438007110),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR07RLL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR07RLR : native3View.lookup (513,9627,0,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9627,0,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,9627,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08LL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR08LLL : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR08LLL : native3View.lookup (513,9627,1,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9627,1,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR08LLR : native3View.lookup (513,9627,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9627,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,9627,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(0,1768559438007110),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(1768559438007110,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,9628,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LLL : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]

theorem exactR10LLL : native3View.lookup (513,9628,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9628,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LLR : native3View.lookup (513,9628,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9628,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2690900777353873),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,9628,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,9629,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR12L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR12LLL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLL : native3View.lookup (513,9629,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9629,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-2152720621883098,-1883630544147711),(-8159090380113836,-6799241983428197),(-2690900777353873,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 8, 5, 0]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,9629,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR13LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (513,9630,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9630,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 8 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done .done))

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR13RRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR13RRR : native3View.lookup (513,9630,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9630,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,9630,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR14LRL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LRL : native3View.lookup (513,9630,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9630,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (513,9630,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9630,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,0) .done .done) .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (513,9630,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (513,9630,4,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,9630,4,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 3, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR15RRL : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-4759469388399738,-4419507289228328),(-1883630544147711,-1614540466412324),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,9630,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B195
