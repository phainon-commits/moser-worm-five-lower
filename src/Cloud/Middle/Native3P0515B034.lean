import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0515B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def boxR00L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def boxR00LL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (515,2154,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def boxR01L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def boxR01LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def boxR01LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(0,538180155470774)]

theorem exactR01LLL : native3View.lookup (515,2154,6,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2154,6,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-2719696793371279,-2039772595028460),(0,538180155470774)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (515,2154,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR02L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR02LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR02LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR02LRR : native3View.lookup (515,2156,0,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,0,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR02RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR02RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR02RRR : native3View.lookup (515,2156,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,1,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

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

theorem source_R02 : hybridView.lookup (515,2156,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR03LLL : native3View.lookup (515,2156,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR03LRL : native3View.lookup (515,2156,3,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,3,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR03RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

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

theorem source_R03 : hybridView.lookup (515,2156,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR04LLR : native3View.lookup (515,2156,4,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,4,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR04LRR : native3View.lookup (515,2156,5,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,5,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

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

theorem source_R04 : hybridView.lookup (515,2156,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR05LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def boxR05LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

theorem exactR05LLL : native3View.lookup (515,2156,6,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2156,6,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(0,1076360310941548)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (515,2156,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR06L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨19443499991068928,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3967135465859072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2351559778130432,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17212636898774784,[12, 0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10193253013629696,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8243636219363584,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052274977874688,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7593597693226752,[4, 0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,3) (.branch (0,1) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR06RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨19443499991068928,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3967135465859072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2351559778130432,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17212636898774784,[12, 0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10193253013629696,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8243636219363584,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052274977874688,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7593597693226752,[4, 0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def boxR06RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨19443499991068928,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3967135465859072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2351559778130432,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17212636898774784,[12, 0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10193253013629696,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8243636219363584,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052274977874688,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7593597693226752,[4, 0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (515,2172,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR07L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR07LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR07LLL : native3View.lookup (515,2172,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2172,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 12, 0]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨19443499991068928,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3967135465859072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2351559778130432,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17212636898774784,[12, 0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10193253013629696,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8243636219363584,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052274977874688,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7593597693226752,[4, 0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,3) (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (1,1) .done (.branch (2,1) (.branch (1,0) .done .done) .done)) .done) .done) .done) .done))

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR07RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR07RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-1076360310941549),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR07RLL : native3View.lookup (515,2172,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2172,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-1076360310941549,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5, 4, 12, 0]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨19443499991068928,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3967135465859072,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2351559778130432,[3, 4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨17212636898774784,[12, 0, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10193253013629696,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8243636219363584,[3, 4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3052274977874688,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨7593597693226752,[4, 0, 6, 2, 1, 3, 5]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (0,1) (.branch (2,3) (.branch (1,3) (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done .done)) .done) .done) .done) .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (515,2172,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR08LLL : native3View.lookup (515,2173,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2173,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR08LLR : native3View.lookup (515,2173,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2173,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 7 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR08LRL : native3View.lookup (515,2173,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2173,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR08LRR : native3View.lookup (515,2173,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2173,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08RL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)) .done)

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR08RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR08RRR : native3View.lookup (515,2173,4,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2173,4,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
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

theorem source_R08 : hybridView.lookup (515,2173,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR09L : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR09LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-8159090380113836,-6799241983428197),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-6799241983428197,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-538180155470775,0),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (515,2173,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR10L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR10LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR10LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR10LLL : native3View.lookup (515,2175,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2175,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨27651618136430336,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨15646482661669632,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨28759493239827968,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR10LRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR10LRL : native3View.lookup (515,2175,1,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2175,1,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨27651618136430336,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨15646482661669632,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨28759493239827968,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR10RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR10RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR10RLL : native3View.lookup (515,2175,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2175,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨27651618136430336,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨15646482661669632,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨28759493239827968,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR10RRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR10RRL : native3View.lookup (515,2175,3,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2175,3,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨27651618136430336,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨15646482661669632,[2, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨28759493239827968,[0, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (515,2175,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR11LLR : native3View.lookup (515,2177,0,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,0,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR11LRR : native3View.lookup (515,2177,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR11RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR11RRR : native3View.lookup (515,2177,2,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,2,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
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

theorem source_R11 : hybridView.lookup (515,2177,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR12LLL : native3View.lookup (515,2177,3,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,3,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR12LLR : native3View.lookup (515,2177,4,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,4,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 7 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR12LRR : native3View.lookup (515,2177,5,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,5,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR12RRL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR12RRR : native3View.lookup (515,2177,6,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,6,0),boxR12RRR,exactR12RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (515,2177,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR13L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR13LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR13LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR13LLL : native3View.lookup (515,2177,7,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,7,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR13LLR : native3View.lookup (515,2177,8,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,8,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]

def boxR13RL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR13RLL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR13RLR : native3View.lookup (515,2177,9,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,9,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(0,1076360310941548)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (515,2177,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,60131020892241743),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR14L : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def boxR14LL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

def boxR14LLL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR14LLL : native3View.lookup (515,2177,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]

theorem exactR14LLR : native3View.lookup (515,2177,11,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,11,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 5 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

def boxR14LRL : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR14LRL : native3View.lookup (515,2177,12,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,12,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-1359848396685640,0),(0,1076360310941548)]

theorem exactR14LRR : native3View.lookup (515,2177,13,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2177,13,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 5 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-2719696793371279,0),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) (.branch (1,3) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (515,2177,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60131020892241743,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15L : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15LL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15LLL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR15LLL : native3View.lookup (515,2178,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2178,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR15LLR : native3View.lookup (515,2178,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2178,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 7 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15LRL : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR15LRR : native3View.lookup (515,2178,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2178,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]

def boxR15RRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-6799241983428197,-6459279884256787),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(0,1076360310941548)]

theorem exactR15RRR : native3View.lookup (515,2178,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(515,2178,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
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

theorem source_R15 : hybridView.lookup (515,2178,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0515B034
