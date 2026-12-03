import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B754
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR00L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR00RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR00RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

theorem exactR00RLR : native3View.lookup (768,36175,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36175,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,36175,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR01L : Box := [(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR01RL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR01RLL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (768,36175,1,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36175,1,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨45423704516386048,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6831932818369280,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19801956703172608,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,36175,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

theorem exactR02LLL : native3View.lookup (768,36176,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36176,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨7552109661804032,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨44695455285121792,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14821468112909056,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4988560978093056,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨7552109661804032,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨44695455285121792,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14821468112909056,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4988560978093056,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

theorem exactR02RLL : native3View.lookup (768,36176,1,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36176,1,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨7552109661804032,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨44695455285121792,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14821468112909056,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4988560978093056,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨7552109661804032,[3, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨44695455285121792,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨14821468112909056,[6, 2, 7, 1, 3, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4988560978093056,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,36176,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨52451816412557056,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12173032338360576,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7432745287010304,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LRL : native3View.lookup (768,36178,0,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36178,0,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(73100456770960552,75458536021636699),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨52451816412557056,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12173032338360576,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7432745287010304,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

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

def boxR03R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨52451816412557056,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12173032338360576,[8, 5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7432745287010304,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,36178,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR04LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR04LRR : native3View.lookup (768,36182,0,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36182,0,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,36182,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR05LRL : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR05LRR : native3View.lookup (768,36182,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36182,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨38418351203910656,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20408054377464832,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13231188456552448,[7, 1, 3, 4, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,36182,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨22323188907697408,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4267767575169536,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9148562858440704,[6, 2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19707532050074880,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9532340638372608,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7078202008172800,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR06LLR : native3View.lookup (768,36183,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36183,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 2 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨22323188907697408,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4267767575169536,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9148562858440704,[6, 2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19707532050074880,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9532340638372608,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7078202008172800,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨22323188907697408,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4267767575169536,[6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9148562858440704,[6, 2, 7, 10, 1, 11, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19707532050074880,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9532340638372608,[6, 2, 7, 10, 1, 3, 5, 4, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7078202008172800,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,36183,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR07LLL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨30905020453918720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26129864688409344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10868434745884416,[5, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4154274149715456,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR07LLR : native3View.lookup (768,36186,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36186,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07LRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨30905020453918720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26129864688409344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10868434745884416,[5, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4154274149715456,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07LRR : native3View.lookup (768,36186,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36186,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨30905020453918720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26129864688409344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10868434745884416,[5, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4154274149715456,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR07RRL : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨30905020453918720,[6, 2, 7, 10, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨26129864688409344,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨10868434745884416,[5, 12, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4154274149715456,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR07RRR : native3View.lookup (768,36186,2,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36186,2,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 4 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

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

theorem source_R07 : hybridView.lookup (768,36186,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨38042747371232768,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18832405325806848,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11121436456925952,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4061004883962368,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

theorem exactR08LRL : native3View.lookup (768,36191,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36191,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨38042747371232768,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18832405325806848,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11121436456925952,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4061004883962368,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨38042747371232768,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨18832405325806848,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11121436456925952,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4061004883962368,[9, 6, 2, 7, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,36191,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR09LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR09LLR : native3View.lookup (768,36204,9,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,9,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR09LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR09LRL : native3View.lookup (768,36204,10,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,10,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR09LRR : native3View.lookup (768,36204,11,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,11,0),boxR09LRR,exactR09LRR,hit⟩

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

def boxR09R : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR09RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(0,1768559438007110),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR09RRR : native3View.lookup (768,36204,12,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,12,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,36204,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLL : native3View.lookup (768,36204,31,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,31,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (768,36204,32,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,32,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR10LRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LRL : native3View.lookup (768,36204,33,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,33,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR10LRR : native3View.lookup (768,36204,34,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,34,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR10RLL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RLL : native3View.lookup (768,36204,35,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,35,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR10RLR : native3View.lookup (768,36204,36,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,36,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR10RRL : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RRL : native3View.lookup (768,36204,37,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,37,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,68384298269608258),(339563412097365133,341331971535372243),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR10RRR : native3View.lookup (768,36204,38,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36204,38,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (768,36204,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR11L : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (768,36206,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (768,36206,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR11LRL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11LRL : native3View.lookup (768,36206,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR11LRR : native3View.lookup (768,36206,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RLL : native3View.lookup (768,36206,8,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,8,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RLR : native3View.lookup (768,36206,9,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,9,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def boxR11RRL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RRL : native3View.lookup (768,36206,10,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,10,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

theorem exactR11RRR : native3View.lookup (768,36206,11,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,11,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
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

theorem source_R11 : hybridView.lookup (768,36206,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR12L : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12LL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12LLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12LLR : native3View.lookup (768,36206,12,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,12,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def boxR12LRL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

theorem exactR12LRR : native3View.lookup (768,36206,13,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,13,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RLL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RLL : native3View.lookup (768,36206,14,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,14,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(3537118876014220,5305678314021330),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RLR : native3View.lookup (768,36206,15,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,15,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def boxR12RRL : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRL : native3View.lookup (768,36206,16,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,16,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(67205258644270184,68384298269608258),(341331971535372243,342216251254375798),(5305678314021330,7074237752028440),(-6119317785085377,-5439393586742557),(-5381801554707744,-5112711476972357),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

theorem exactR12RRR : native3View.lookup (768,36206,17,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36206,17,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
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

theorem source_R12 : hybridView.lookup (768,36206,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨53307823554318848,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18749770483609088,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR13RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,36211,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14LLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (768,36211,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,36211,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))) .done))

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR14RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR14RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (768,36211,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-8159090380113836,-6799241983428197),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨53307823554318848,[8, 4, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18749770483609088,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 8, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (0,3) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5381801554707744,-4843621399236970),(-6799241983428197,-5439393586742557),(-6996342021120067,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,36211,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B754
