import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B116
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR00LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR00LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2690900777353873),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

theorem exactR00LRL : native3View.lookup (513,7662,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7662,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨25761475226574080,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17225492291589632,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨15355654620616448,[12, 0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9073878394232064,[11, 4, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4641093504915712,[12, 0, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (513,7662,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR01L : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR01LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR01LLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR01LLL : native3View.lookup (513,7662,5,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7662,5,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨25761475226574080,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17225492291589632,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨15355654620616448,[12, 0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9073878394232064,[11, 4, 12, 0, 9, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨4641093504915712,[12, 0, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR01LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

theorem exactR01LRL : native3View.lookup (513,7662,6,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7662,6,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-538180155470775,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 8 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,7662,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done .done)) .done))

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02RRL : native3View.lookup (513,7666,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR02RRR : native3View.lookup (513,7666,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (513,7666,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR03LLR : native3View.lookup (513,7666,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR03RLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR03RLL : native3View.lookup (513,7666,3,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,3,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (513,7666,4,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,4,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (513,7666,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR04LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (513,7666,5,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,5,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (513,7666,6,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,6,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (513,7666,7,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,7,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,7666,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR05LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (513,7666,8,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7666,8,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,7666,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06LLL : native3View.lookup (513,7670,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06LLR : native3View.lookup (513,7670,1,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,1,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 1 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06RLL : native3View.lookup (513,7670,2,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,2,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR06RLR : native3View.lookup (513,7670,3,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,3,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 1 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR06RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,7670,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07LLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR07LLL : native3View.lookup (513,7670,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR07RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR07RLL : native3View.lookup (513,7670,5,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7670,5,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 1 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,7670,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR08L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR08RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR08RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR08RLL : native3View.lookup (513,7671,0,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7671,0,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR08RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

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

theorem source_R08 : hybridView.lookup (513,7671,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR09LLL : native3View.lookup (513,7671,1,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7671,1,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR09LRL : native3View.lookup (513,7671,2,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7671,2,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR09RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,3) .done .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,7671,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR10RLL : native3View.lookup (513,7672,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR10RLR : native3View.lookup (513,7672,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR10RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR10RRL : native3View.lookup (513,7672,2,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,2,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR10RRR : native3View.lookup (513,7672,3,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,3,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (513,7672,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LLL : native3View.lookup (513,7672,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LLR : native3View.lookup (513,7672,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LRL : native3View.lookup (513,7672,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11LRR : native3View.lookup (513,7672,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,7,0),boxR11LRR,exactR11LRR,hit⟩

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

def boxR11R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR11RLL : native3View.lookup (513,7672,8,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7672,8,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR11RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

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

theorem source_R11 : hybridView.lookup (513,7672,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(60131020892241743,61310060517579817),(325414936593308252,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12L : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12LL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12LLL : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 6 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(60131020892241743,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12RL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12RLL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR12RRL : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR12RRL : native3View.lookup (513,7673,0,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7673,0,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (513,7673,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR13LLL : native3View.lookup (513,7673,1,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7673,1,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR13LLR : native3View.lookup (513,7673,2,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7673,2,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR13LRL : native3View.lookup (513,7673,3,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7673,3,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR13LRR : native3View.lookup (513,7673,4,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7673,4,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 6 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def boxR13RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-3399620991714099),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) .done .done) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 6 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,7673,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14RL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14RLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14RLL : native3View.lookup (513,7675,0,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7675,0,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR14RLR : native3View.lookup (513,7675,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7675,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR14RRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,7675,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15LL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15LLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR15LLL : native3View.lookup (513,7675,2,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7675,2,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR15RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

theorem exactR15RLL : native3View.lookup (513,7675,3,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,7675,3,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R15 : hybridView.lookup (513,7675,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B116
