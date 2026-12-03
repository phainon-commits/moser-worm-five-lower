import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0513B153
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR00LLL : native3View.lookup (513,8518,4,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8518,4,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-538180155470775,0)]

theorem exactR00LLR : native3View.lookup (513,8518,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8518,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 7 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR00RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

def boxR00RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

theorem exactR00RLL : native3View.lookup (513,8518,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8518,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (513,8518,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR01L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR01LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

def boxR01LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR01LLL : native3View.lookup (513,8519,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8519,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-538180155470775,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨51138829729796096,[10, 1, 11, 3, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨20918764308131840,[10, 1, 11, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR01LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]

theorem exactR01LRL : native3View.lookup (513,8519,1,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8519,1,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-679924198342820,0),(-538180155470775,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨51138829729796096,[10, 1, 11, 3, 4, 12, 0, 2]⟩,.terminal⟩,⟨⟨20918764308131840,[10, 1, 11, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR01RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-538180155470775,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done .done) .done)

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def boxR01RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

theorem exactR01RRL : native3View.lookup (513,8519,2,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8519,2,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-538180155470775,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (513,8519,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LLL : native3View.lookup (513,8526,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8526,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR02LLR : native3View.lookup (513,8526,1,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8526,1,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR02RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2690900777353873),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (513,8526,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

theorem exactR03LLL : native3View.lookup (513,8528,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8528,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-679924198342820,0),(-1076360310941549,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨39653416907042560,[12, 0, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21474673116430336,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10929504014455040,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR03RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,-679924198342820),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done)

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

theorem source_R03 : hybridView.lookup (513,8528,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LLL : native3View.lookup (513,8529,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8529,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR04LRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LRL : native3View.lookup (513,8529,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8529,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR04LRR : native3View.lookup (513,8529,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8529,2,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RLL : native3View.lookup (513,8529,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8529,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR04RRL : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-679924198342820,0),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (513,8529,4,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8529,4,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (513,8529,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05LLL : native3View.lookup (513,8530,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8530,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LLR : native3View.lookup (513,8530,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8530,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR05LRL : native3View.lookup (513,8530,5,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8530,5,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR05LRR : native3View.lookup (513,8530,6,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8530,6,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (513,8530,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (513,8530,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]

def boxR07L : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR07LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR07LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LLL : native3View.lookup (513,8531,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8531,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 7 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def boxR07LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR07LRL : native3View.lookup (513,8531,2,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8531,2,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (513,8531,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-1076360310941549,0)]

def boxR08L : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(63668139768255964,66026219018932111),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (513,8531,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨12615946639946496,[12, 0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3193845911407360,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10959030019537408,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4698626171607808,[3, 4, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19128646714911232,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6154979783892480,[10, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15306518796625152,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (513,8536,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨12615946639946496,[12, 0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3193845911407360,[3, 4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10959030019537408,[12, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨4698626171607808,[3, 4, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19128646714911232,[12, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6154979783892480,[10, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15306518796625152,[5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (513,8536,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-1076360310941549,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨30444028964783872,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5844439819897600,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨13075616522279936,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528452640374528,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2049535127133440,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18179447113815296,[5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1936073849643264,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (1,3) .done .done)))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def boxR11RLL : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨30444028964783872,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5844439819897600,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨13075616522279936,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528452640374528,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2049535127133440,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18179447113815296,[5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1936073849643264,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (513,8538,0,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8538,0,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(1768559438007110,3537118876014220),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨30444028964783872,[12, 0, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5844439819897600,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨13075616522279936,[6, 2, 7, 1, 3, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨528452640374528,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2049535127133440,[6, 2, 7, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18179447113815296,[5, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1936073849643264,[6, 2, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (513,8538,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LLL : native3View.lookup (513,8554,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LLR : native3View.lookup (513,8554,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR12LRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR12LRL : native3View.lookup (513,8554,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR12LRR : native3View.lookup (513,8554,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,3,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RLL : native3View.lookup (513,8554,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (513,8554,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12RRL : native3View.lookup (513,8554,6,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,6,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (513,8554,7,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,7,0),boxR12RRR,exactR12RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (513,8554,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (513,8554,8,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,8,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR13LRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LRL : native3View.lookup (513,8554,9,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,9,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR13LRR : native3View.lookup (513,8554,10,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,10,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR13RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done)

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (513,8554,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (513,8554,11,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,11,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14LLR : native3View.lookup (513,8554,12,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,12,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (513,8554,13,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,13,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR14LRR : native3View.lookup (513,8554,14,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,14,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR14RLR : native3View.lookup (513,8554,15,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8554,15,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14RRL : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (513,8554,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15LRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15LRR : native3View.lookup (513,8557,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8557,0,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15RLR : native3View.lookup (513,8557,1,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8557,1,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRL : native3View.lookup (513,8557,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8557,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-3767261088295421,-3229080932824647),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR15RRR : native3View.lookup (513,8557,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(513,8557,3,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (513,8557,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0513B153
