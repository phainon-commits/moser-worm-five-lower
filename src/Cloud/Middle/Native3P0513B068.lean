import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B068
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR00LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR00LLL : native3View.lookup (513,6623,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6623,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨36414130597633536,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28668931690260992,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6974531750033408,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨36414130597633536,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28668931690260992,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6974531750033408,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,6623,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR01LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨36414130597633536,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28668931690260992,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6974531750033408,[12, 0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,6623,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR02L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨22189167216540416,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12274605002844160,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1538860406864128,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨16624255079927552,[2, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19430706331751680,[10, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR02RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨22189167216540416,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨12274605002844160,[10, 1, 8, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1538860406864128,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨16624255079927552,[2, 10, 1, 5, 4, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19430706331751680,[10, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,6626,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR03RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR03RRL : native3View.lookup (513,6630,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,6630,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR04LRL : native3View.lookup (513,6630,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR04LRR : native3View.lookup (513,6630,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR04RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR04RRL : native3View.lookup (513,6630,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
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

theorem source_R04 : hybridView.lookup (513,6630,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR05LLL : native3View.lookup (513,6630,4,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,4,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR05LLR : native3View.lookup (513,6630,5,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6630,5,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR05RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (513,6630,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,60131020892241743),(325414936593308252,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR06L : Box := [(58951981266903670,60131020892241743),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR06RL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR06RRL : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR06RRL : native3View.lookup (513,6631,0,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,0,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,6631,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR07LRL : native3View.lookup (513,6631,1,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,1,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR07LRR : native3View.lookup (513,6631,2,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,2,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR07RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR07RRL : native3View.lookup (513,6631,3,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,3,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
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

theorem source_R07 : hybridView.lookup (513,6631,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR08L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR08LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR08LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR08LLL : native3View.lookup (513,6631,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

theorem exactR08LLR : native3View.lookup (513,6631,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6631,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR08RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def boxR08RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,6631,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09RL : Box := [(58951981266903670,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR09RRL : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR09RRL : native3View.lookup (513,6633,0,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6633,0,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(58951981266903670,60131020892241743),(334257733783343802,336026293221350912),(1768559438007110,2652839157010665),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,6633,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,59541501079572706),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10L : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10LL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10LLL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR10LLL : native3View.lookup (513,6634,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6634,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10LRL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR10LRL : native3View.lookup (513,6634,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6634,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10RL : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10RLL : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR10RRL : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR10RRL : native3View.lookup (513,6634,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6634,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,6634,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11L : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11LL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11LRL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR11LRR : native3View.lookup (513,6635,0,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6635,0,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11RL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR11RRL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR11RRR : native3View.lookup (513,6635,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6635,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,6635,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12L : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12LL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12LLL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR12LLL : native3View.lookup (513,6635,2,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6635,2,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12LRL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR12LRL : native3View.lookup (513,6635,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6635,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12RL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12RLL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-9518938776799475,-8839014578456656),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR12RRL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR12RRL : native3View.lookup (513,6635,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6635,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8839014578456656,-8159090380113836),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,6635,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,59541501079572706),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR13L : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR13LL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,6636,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,59541501079572706),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR14L : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR14LL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR14LLL : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR14LLL : native3View.lookup (513,6636,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6636,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,59541501079572706),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR14RL : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR14RLL : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR14RLL : native3View.lookup (513,6636,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6636,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-2690900777353873,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,59541501079572706),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,6636,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(59541501079572706,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15L : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15LL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15LLL : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR15LLR : native3View.lookup (513,6637,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6637,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15RL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15RLL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-8159090380113836,-7479166181771017),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR15RLR : native3View.lookup (513,6637,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6637,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def boxR15RRL : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-4305441243766195,-3767261088295421),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(2652839157010665,3537118876014220),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098),(-7479166181771017,-6799241983428197),(-3767261088295421,-3229080932824647),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

theorem exactR15RRR : native3View.lookup (513,6637,2,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,6637,2,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,6637,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B068
