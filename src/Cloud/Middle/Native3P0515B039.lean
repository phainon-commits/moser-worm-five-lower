import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0515B039
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-1359848396685640,0),(0,1076360310941548)]

def boxR00L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def boxR00LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def boxR00LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR00LLL : native3View.lookup (515,2325,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2325,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR00LLR : native3View.lookup (515,2325,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2325,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 5 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def boxR00LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR00LRL : native3View.lookup (515,2325,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2325,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (515,2325,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR01L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (2,0) .done .done))

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR01LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 5]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR01LRR : native3View.lookup (515,2326,0,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,0,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 1 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR01RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR01RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR01RLL : native3View.lookup (515,2326,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR01RLR : native3View.lookup (515,2326,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR01RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR01RRL : native3View.lookup (515,2326,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (515,2326,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR02L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (2,3) (.branch (0,3) (.branch (0,1) (.branch (2,1) .done .done) .done) .done) .done)) .done))

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR02LLR : native3View.lookup (515,2326,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR02LRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

theorem exactR02LRL : native3View.lookup (515,2326,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 1 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR02RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR02RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR02RLL : native3View.lookup (515,2326,6,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,6,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR02RLR : native3View.lookup (515,2326,7,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,7,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR02RRL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR02RRL : native3View.lookup (515,2326,8,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2326,8,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (515,2326,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,0),(0,1076360310941548)]

def boxR03L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR03LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR03RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (515,2326,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR04L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (515,2340,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR05L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR05LL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR05LLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR05LLR : native3View.lookup (515,2340,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2340,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR05LRL : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR05LRL : native3View.lookup (515,2340,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2340,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR05LRR : native3View.lookup (515,2340,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2340,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR05RL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR05RLL : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR05RLL : native3View.lookup (515,2340,3,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2340,3,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(63668139768255964,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 5 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (515,2340,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR06L : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (515,2340,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR07L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (0,1) .done .done) .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (515,2341,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR08L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR08LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR08LLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08LLL : native3View.lookup (515,2341,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08LLR : native3View.lookup (515,2341,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR08LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08LRL : native3View.lookup (515,2341,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08LRR : native3View.lookup (515,2341,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR08RL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR08RLL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08RLL : native3View.lookup (515,2341,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

theorem exactR08RLR : native3View.lookup (515,2341,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (515,2341,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR09L : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR09LL : Box := [(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done)) .done) .done)

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR09LRL : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) (.branch (1,3) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR09LRR : native3View.lookup (515,2341,6,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2341,6,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,63668139768255964),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (515,2341,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (515,2376,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,3) .done .done) .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (515,2376,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2376,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (515,2376,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2376,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (515,2376,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2376,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (515,2376,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (515,2384,0,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2384,0,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-1076360310941549,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (515,2384,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done .done))

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (515,2392,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2392,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 1 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (515,2392,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 12, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(2152720621883097,4305441243766194)]

theorem exactR14RLR : native3View.lookup (515,2392,1,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2392,1,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 1 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (515,2392,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨23928823661669632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨33196589399093504,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨5164676500288768,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9767504476876032,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15RL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15RLL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨23928823661669632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨33196589399093504,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨5164676500288768,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9767504476876032,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR15RLR : native3View.lookup (515,2480,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2480,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 1 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR15RRL : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨23928823661669632,[2, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨33196589399093504,[2, 1, 11, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨5164676500288768,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9767504476876032,[1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,1768559438007110),(-12238635570170754,-10878787173485114),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR15RRR : native3View.lookup (515,2480,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2480,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (515,2480,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0515B039
