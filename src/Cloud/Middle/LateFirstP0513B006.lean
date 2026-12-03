import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B006
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60720540704910780,61310060517579817),(327183496031315362,328952055469322472),(3094979016512442,3537118876014220),(-1359848396685640,-679924198342820),(-3030610539838160,-2152720621883098),(-5439393586742557,-4079545190056918),(-4305441243766195,-3444285981450500),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (513,6896,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨57293638194592000,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨14763955843335936,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (513,6911,4,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨13236822366840320,[10, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨49927733853264384,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨8893037817823232,[10, 1, 5, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (513,6923,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨27443422082554112,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨44614171955373824,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (513,7008,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(337794852659358022,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def boxR04L : Box := [(60131020892241743,60720540704910780),(337794852659358022,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(60720540704910780,61310060517579817),(337794852659358022,339563412097365133),(4421398595017775,5305678314021330),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (513,7009,8,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-1076360310941549,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR05LL : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-1076360310941549,0)]

def boxR05LRL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]

def boxR05LRLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-9518938776799475),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done))

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]

def boxR05LRLRL : Box := [(60131020892241743,60720540704910780),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]

def ruleR05LRLRL : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05LRLRL : EfficientHigh.check ruleR05LRLRL boxR05LRLRL = true := by decide +kernel

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRL boxR05LRLRL).symm.trans geometryR05LRLRL) hit

def boxR05LRLRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1019886297514230),(-1076360310941549,0)]

def boxR05LRLRRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]

def boxR05LRLRRLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]

def ruleR05LRLRRLL : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05LRLRRLL : EfficientHigh.check ruleR05LRLRRLL boxR05LRLRRLL = true := by decide +kernel

theorem areaR05LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLL boxR05LRLRRLL).symm.trans geometryR05LRLRRLL) hit

def boxR05LRLRRLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]

def boxR05LRLRRLRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3229080932824647),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]

def ruleR05LRLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR05LRLRRLRL : EfficientHigh.check ruleR05LRLRRLRL boxR05LRLRRLRL = true := by decide +kernel

theorem areaR05LRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLRL boxR05LRLRRLRL).symm.trans geometryR05LRLRRLRL) hit

def boxR05LRLRRLRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4759469388399738,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-1359848396685640,-1189867347099935),(-1076360310941549,0)]

def ruleR05LRLRRLRR : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done))

theorem geometryR05LRLRRLRR : EfficientHigh.check ruleR05LRLRRLRR boxR05LRLRRLRR = true := by decide +kernel

theorem areaR05LRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRLRR boxR05LRLRRLRR).symm.trans geometryR05LRLRRLRR) hit

theorem areaR05LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRLR 6 hit with left | right
  · exact areaR05LRLRRLRL p w left
  · exact areaR05LRLRRLRR p w right

theorem areaR05LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRRL 3 hit with left | right
  · exact areaR05LRLRRLL p w left
  · exact areaR05LRLRRLR p w right

def boxR05LRLRRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2152720621883098),(-1189867347099935,-1019886297514230),(-1076360310941549,0)]

def ruleR05LRLRRR : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05LRLRRR : EfficientHigh.check ruleR05LRLRRR boxR05LRLRRR = true := by decide +kernel

theorem areaR05LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRRR boxR05LRLRRR).symm.trans geometryR05LRLRRR) hit

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRR 7 hit with left | right
  · exact areaR05LRLRRL p w left
  · exact areaR05LRLRRR p w right

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 0 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 5 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-1019886297514230,-679924198342820),(-1076360310941549,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨21015248150658816,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨9259372427401216,[12, 0, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4401773972282368,[1, 4, 12, 0, 2, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14350132885244160,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13025986198532864,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨4025067580699904,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5980012823108608,[6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 7 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) .terminal))⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (513,7066,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3950302509246505,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3449746505926694),(-2209753644614165,-2039772595028460),(-1076360310941549,-538180155470775)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (513,7247,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(59541501079572706,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-1359848396685640),(-3886947310840538,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3447268445267729),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (513,7248,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08L : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RL : Box := [(61015300611245298,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLL : Box := [(61015300611245298,61162680564412557),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨4390925087494400,[9, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨44594123655468032,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨23072545294965504,[9, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3296353452258494),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRL : EfficientHigh.check ruleR08RLRRL boxR08RLRRL = true := by decide +kernel

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRL boxR08RLRRL).symm.trans geometryR08RLRRL) hit

def boxR08RLRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1699810495857050,-1529829446271345),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRL : EfficientHigh.check ruleR08RLRRRL boxR08RLRRRL = true := by decide +kernel

theorem areaR08RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRL boxR08RLRRRL).symm.trans geometryR08RLRRRL) hit

def boxR08RLRRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRRL : EfficientHigh.check ruleR08RLRRRRL boxR08RLRRRRL = true := by decide +kernel

theorem areaR08RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRL boxR08RLRRRRL).symm.trans geometryR08RLRRRRL) hit

def boxR08RLRRRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRRLL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRRLLL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3262717192541571),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRLLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRRRLLL : EfficientHigh.check ruleR08RLRRRRRLLL boxR08RLRRRRRLLL = true := by decide +kernel

theorem areaR08RLRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRLLL boxR08RLRRRRRLLL).symm.trans geometryR08RLRRRRRLLL) hit

def boxR08RLRRRRRLLR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3262717192541571,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRRLLRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(4863538454519552,5084608384270441),(-1529829446271345,-1359848396685640),(-3262717192541571,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRLLRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRRRLLRL : EfficientHigh.check ruleR08RLRRRRRLLRL boxR08RLRRRRRLLRL = true := by decide +kernel

theorem areaR08RLRRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRLLRL boxR08RLRRRRRLLRL).symm.trans geometryR08RLRRRRRLLRL) hit

def boxR08RLRRRRRLLRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(5084608384270441,5305678314021330),(-1529829446271345,-1359848396685640),(-3262717192541571,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR08RLRRRRRLLRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(5084608384270441,5305678314021330),(-1529829446271345,-1359848396685640),(-3262717192541571,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-4036351166030808),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08RLRRRRRLLRRL : EfficientHigh.check ruleR08RLRRRRRLLRRL boxR08RLRRRRRLLRRL = true := by decide +kernel

theorem areaR08RLRRRRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRLLRRL boxR08RLRRRRRLLRRL).symm.trans geometryR08RLRRRRRLLRRL) hit

def boxR08RLRRRRRLLRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333594523994091135),(5084608384270441,5305678314021330),(-1529829446271345,-1359848396685640),(-3262717192541571,-3229080932824647),(-5439393586742557,-5099431487571148),(-4036351166030808,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RLRRRRRLLRRR : EfficientHigh.check ruleR08RLRRRRRLLRRR boxR08RLRRRRRLLRRR = true := by decide +kernel

theorem areaR08RLRRRRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRLLRRR boxR08RLRRRRRLLRRR).symm.trans geometryR08RLRRRRRLLRRR) hit

theorem areaR08RLRRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRRRLLRR 6 hit with left | right
  · exact areaR08RLRRRRRLLRRL p w left
  · exact areaR08RLRRRRRLLRRR p w right

theorem areaR08RLRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRRRLLR 2 hit with left | right
  · exact areaR08RLRRRRRLLRL p w left
  · exact areaR08RLRRRRRLLRR p w right

theorem areaR08RLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRRRLL 4 hit with left | right
  · exact areaR08RLRRRRRLLL p w left
  · exact areaR08RLRRRRRLLR p w right

def boxR08RLRRRRRLR : Box := [(61162680564412557,61310060517579817),(333594523994091135,333815593923842024),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRLR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRRRLR : EfficientHigh.check ruleR08RLRRRRRLR boxR08RLRRRRRLR = true := by decide +kernel

theorem areaR08RLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRLR boxR08RLRRRRRLR).symm.trans geometryR08RLRRRRRLR) hit

theorem areaR08RLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRRRL 1 hit with left | right
  · exact areaR08RLRRRRRLL p w left
  · exact areaR08RLRRRRRLR p w right

def boxR08RLRRRRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,333815593923842024),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5099431487571148,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RLRRRRRR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRRRR : EfficientHigh.check ruleR08RLRRRRRR boxR08RLRRRRRR = true := by decide +kernel

theorem areaR08RLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRRR boxR08RLRRRRRR).symm.trans geometryR08RLRRRRRR) hit

theorem areaR08RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRRR 5 hit with left | right
  · exact areaR08RLRRRRRL p w left
  · exact areaR08RLRRRRRR p w right

theorem areaR08RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRR 2 hit with left | right
  · exact areaR08RLRRRRL p w left
  · exact areaR08RLRRRRR p w right

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRR 3 hit with left | right
  · exact areaR08RLRRRL p w left
  · exact areaR08RLRRRR p w right

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 4 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 7 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(61015300611245298,61310060517579817),(333815593923842024,334257733783343802),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : tailAdaptiveView.lookup (513,7340,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit

def boxR09LRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LRRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LRRLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LRRLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLL : EfficientHigh.check ruleR09LRRLL boxR09LRRLL = true := by decide +kernel

theorem areaR09LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLL boxR09LRRLL).symm.trans geometryR09LRRLL) hit

def boxR09LRRLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09LRRLRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLRL : EfficientHigh.check ruleR09LRRLRL boxR09LRRLRL = true := by decide +kernel

theorem areaR09LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLRL boxR09LRRLRL).symm.trans geometryR09LRRLRL) hit

def boxR09LRRLRR : Box := [(61015300611245298,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LRRLRR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLRR : EfficientHigh.check ruleR09LRRLRR boxR09LRRLRR = true := by decide +kernel

theorem areaR09LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLRR boxR09LRRLRR).symm.trans geometryR09LRRLRR) hit

theorem areaR09LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRLR 1 hit with left | right
  · exact areaR09LRRLRL p w left
  · exact areaR09LRRLRR p w right

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRL 2 hit with left | right
  · exact areaR09LRRLL p w left
  · exact areaR09LRRLR p w right

def boxR09LRRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRR : EfficientHigh.check ruleR09LRRR boxR09LRRR = true := by decide +kernel

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRR boxR09LRRR).symm.trans geometryR09LRRR) hit

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 6 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit

def boxR09RLR : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLRL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLRLL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLRLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRLL : EfficientHigh.check ruleR09RLRLL boxR09RLRLL = true := by decide +kernel

theorem areaR09RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRLL boxR09RLRLL).symm.trans geometryR09RLRLL) hit

def boxR09RLRLR : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLRLRL : Box := [(60720540704910780,61015300611245298),(332489174345336692,332931314204838469),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLRLRLL : Box := [(60720540704910780,61015300611245298),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RLRLRLLL : Box := [(60720540704910780,61015300611245298),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR09RLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RLRLRLLL : EfficientHigh.check ruleR09RLRLRLLL boxR09RLRLRLLL = true := by decide +kernel

theorem areaR09RLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRLRLLL boxR09RLRLRLLL).symm.trans geometryR09RLRLRLLL) hit

def boxR09RLRLRLLR : Box := [(60720540704910780,61015300611245298),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLRLRLLR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRLRLLR : EfficientHigh.check ruleR09RLRLRLLR boxR09RLRLRLLR = true := by decide +kernel

theorem areaR09RLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRLRLLR boxR09RLRLRLLR).symm.trans geometryR09RLRLRLLR) hit

theorem areaR09RLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRLRLL 7 hit with left | right
  · exact areaR09RLRLRLLL p w left
  · exact areaR09RLRLRLLR p w right

def boxR09RLRLRLR : Box := [(60720540704910780,61015300611245298),(332489174345336692,332931314204838469),(4863538454519552,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR09RLRLRLR : EfficientHigh.check ruleR09RLRLRLR boxR09RLRLRLR = true := by decide +kernel

theorem areaR09RLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRLRLR boxR09RLRLRLR).symm.trans geometryR09RLRLRLR) hit

theorem areaR09RLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRLRL 2 hit with left | right
  · exact areaR09RLRLRLL p w left
  · exact areaR09RLRLRLR p w right

def boxR09RLRLRR : Box := [(60720540704910780,61015300611245298),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLRLRR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RLRLRR : EfficientHigh.check ruleR09RLRLRR boxR09RLRLRR = true := by decide +kernel

theorem areaR09RLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRLRR boxR09RLRLRR).symm.trans geometryR09RLRLRR) hit

theorem areaR09RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRLR 1 hit with left | right
  · exact areaR09RLRLRL p w left
  · exact areaR09RLRLRR p w right

theorem areaR09RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLRL 4 hit with left | right
  · exact areaR09RLRLL p w left
  · exact areaR09RLRLR p w right

def boxR09RLRR : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RLRR : EfficientHigh.check ruleR09RLRR boxR09RLRR = true := by decide +kernel

theorem areaR09RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLRR boxR09RLRR).symm.trans geometryR09RLRR) hit

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RLR 6 hit with left | right
  · exact areaR09RLRL p w left
  · exact areaR09RLRR p w right

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRLLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRLLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLL : EfficientHigh.check ruleR09RRLLL boxR09RRLLL = true := by decide +kernel

theorem areaR09RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLL boxR09RRLLL).symm.trans geometryR09RRLLL) hit

def boxR09RRLLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRLLRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR09RRLLRL : EfficientHigh.check ruleR09RRLLRL boxR09RRLLRL = true := by decide +kernel

theorem areaR09RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRL boxR09RRLLRL).symm.trans geometryR09RRLLRL) hit

def boxR09RRLLRR : Box := [(61015300611245298,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRLLRR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLLRR : EfficientHigh.check ruleR09RRLLRR boxR09RRLLRR = true := by decide +kernel

theorem areaR09RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLLRR boxR09RRLLRR).symm.trans geometryR09RRLLRR) hit

theorem areaR09RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLLR 1 hit with left | right
  · exact areaR09RRLLRL p w left
  · exact areaR09RRLLRR p w right

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRLL 2 hit with left | right
  · exact areaR09RRLLL p w left
  · exact areaR09RRLLR p w right

def boxR09RRLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 6 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLLL : FullHigh.Rule := .corner [⟨⟨26348407495342080,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨25972040543080960,[4, 12, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨19737145999504896,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RRRLLL : EfficientHigh.check ruleR09RRRLLL boxR09RRRLLL = true := by decide +kernel

theorem areaR09RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLL boxR09RRRLLL).symm.trans geometryR09RRRLLL) hit

def boxR09RRRLLR : Box := [(61015300611245298,61310060517579817),(332931314204838469,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLLR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLLR : EfficientHigh.check ruleR09RRRLLR boxR09RRRLLR = true := by decide +kernel

theorem areaR09RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLR boxR09RRRLLR).symm.trans geometryR09RRRLLR) hit

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLL 1 hit with left | right
  · exact areaR09RRRLLL p w left
  · exact areaR09RRRLLR p w right

def boxR09RRRLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLLL : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRRLRLLL : EfficientHigh.check ruleR09RRRLRLLL boxR09RRRLRLLL = true := by decide +kernel

theorem areaR09RRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLL boxR09RRRLRLLL).symm.trans geometryR09RRRLRLLL) hit

def boxR09RRRLRLLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLLRL : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLLRLL : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1529829446271345),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLRLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRLLRLL : EfficientHigh.check ruleR09RRRLRLLRLL boxR09RRRLRLLRLL = true := by decide +kernel

theorem areaR09RRRLRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLRLL boxR09RRRLRLLRLL).symm.trans geometryR09RRRLRLLRLL) hit

def boxR09RRRLRLLRLR : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLLRLRL : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3363625971692341,-3296353452258494),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLRLRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRLLRLRL : EfficientHigh.check ruleR09RRRLRLLRLRL boxR09RRRLRLLRLRL = true := by decide +kernel

theorem areaR09RRRLRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLRLRL boxR09RRRLRLLRLRL).symm.trans geometryR09RRRLRLLRLRL) hit

def boxR09RRRLRLLRLRR : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRLLRLRRL : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR09RRRLRLLRLRRL : EfficientHigh.check ruleR09RRRLRLLRLRRL boxR09RRRLRLLRLRRL = true := by decide +kernel

theorem areaR09RRRLRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLRLRRL boxR09RRRLRLLRLRRL).symm.trans geometryR09RRRLRLLRLRRL) hit

def boxR09RRRLRLLRLRRR : Box := [(61015300611245298,61162680564412557),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5099431487571148,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRLLRLRRR : EfficientHigh.check ruleR09RRRLRLLRLRRR boxR09RRRLRLLRLRRR = true := by decide +kernel

theorem areaR09RRRLRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLRLRRR boxR09RRRLRLLRLRRR).symm.trans geometryR09RRRLRLLRLRRR) hit

theorem areaR09RRRLRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRLLRLRR 5 hit with left | right
  · exact areaR09RRRLRLLRLRRL p w left
  · exact areaR09RRRLRLLRLRRR p w right

theorem areaR09RRRLRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRLLRLR 4 hit with left | right
  · exact areaR09RRRLRLLRLRL p w left
  · exact areaR09RRRLRLLRLRR p w right

theorem areaR09RRRLRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRLLRL 3 hit with left | right
  · exact areaR09RRRLRLLRLL p w left
  · exact areaR09RRRLRLLRLR p w right

def boxR09RRRLRLLRR : Box := [(61162680564412557,61310060517579817),(332489174345336692,332931314204838469),(4421398595017775,4863538454519552),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLLRR : FullHigh.Rule := .corner [⟨⟨37288252771719168,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34769341266208768,[5, 0, 9, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RRRLRLLRR : EfficientHigh.check ruleR09RRRLRLLRR boxR09RRRLRLLRR = true := by decide +kernel

theorem areaR09RRRLRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLLRR boxR09RRRLRLLRR).symm.trans geometryR09RRRLRLLRR) hit

theorem areaR09RRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRLLR 0 hit with left | right
  · exact areaR09RRRLRLLRL p w left
  · exact areaR09RRRLRLLRR p w right

theorem areaR09RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRLL 7 hit with left | right
  · exact areaR09RRRLRLLL p w left
  · exact areaR09RRRLRLLR p w right

def boxR09RRRLRLR : Box := [(61015300611245298,61310060517579817),(332489174345336692,332931314204838469),(4863538454519552,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09RRRLRLR : EfficientHigh.check ruleR09RRRLRLR boxR09RRRLRLR = true := by decide +kernel

theorem areaR09RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRLR boxR09RRRLRLR).symm.trans geometryR09RRRLRLR) hit

theorem areaR09RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRL 2 hit with left | right
  · exact areaR09RRRLRLL p w left
  · exact areaR09RRRLRLR p w right

def boxR09RRRLRR : Box := [(61015300611245298,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRL : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRLL : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRRLRRLL : EfficientHigh.check ruleR09RRRLRRLL boxR09RRRLRRLL = true := by decide +kernel

theorem areaR09RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRLL boxR09RRRLRRLL).symm.trans geometryR09RRRLRRLL) hit

def boxR09RRRLRRLR : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRLRL : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1529829446271345),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRLRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRRLRL : EfficientHigh.check ruleR09RRRLRRLRL boxR09RRRLRRLRL = true := by decide +kernel

theorem areaR09RRRLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRLRL boxR09RRRLRRLRL).symm.trans geometryR09RRRLRRLRL) hit

def boxR09RRRLRRLRR : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRLRRL : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRLRRL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRRLRRL : EfficientHigh.check ruleR09RRRLRRLRRL boxR09RRRLRRLRRL = true := by decide +kernel

theorem areaR09RRRLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRLRRL boxR09RRRLRRLRRL).symm.trans geometryR09RRRLRRLRRL) hit

def boxR09RRRLRRLRRR : Box := [(61015300611245298,61162680564412557),(332931314204838469,333373454064340247),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRLRRR : FullHigh.Rule := .corner [⟨⟨43878891092870400,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨21335799927330560,[9, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨6842903017726976,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09RRRLRRLRRR : EfficientHigh.check ruleR09RRRLRRLRRR boxR09RRRLRRLRRR = true := by decide +kernel

theorem areaR09RRRLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRLRRR boxR09RRRLRRLRRR).symm.trans geometryR09RRRLRRLRRR) hit

theorem areaR09RRRLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRLRR 2 hit with left | right
  · exact areaR09RRRLRRLRRL p w left
  · exact areaR09RRRLRRLRRR p w right

theorem areaR09RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRLR 3 hit with left | right
  · exact areaR09RRRLRRLRL p w left
  · exact areaR09RRRLRRLRR p w right

theorem areaR09RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRL 7 hit with left | right
  · exact areaR09RRRLRRLL p w left
  · exact areaR09RRRLRRLR p w right

def boxR09RRRLRRR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RRRLRRRL : EfficientHigh.check ruleR09RRRLRRRL boxR09RRRLRRRL = true := by decide +kernel

theorem areaR09RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRL boxR09RRRLRRRL).symm.trans geometryR09RRRLRRRL) hit

def boxR09RRRLRRRR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRRL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1529829446271345),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RRRLRRRRL : EfficientHigh.check ruleR09RRRLRRRRL boxR09RRRLRRRRL = true := by decide +kernel

theorem areaR09RRRLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRL boxR09RRRLRRRRL).symm.trans geometryR09RRRLRRRRL) hit

def boxR09RRRLRRRRR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,5305678314021330),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRRRL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRRRLL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3363625971692341,-3296353452258494),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRRLL : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRRRRRLL : EfficientHigh.check ruleR09RRRLRRRRRLL boxR09RRRLRRRRRLL = true := by decide +kernel

theorem areaR09RRRLRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRRLL boxR09RRRLRRRRRLL).symm.trans geometryR09RRRLRRRRRLL) hit

def boxR09RRRLRRRRRLR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRRRLRL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09RRRLRRRRRLRLL : Box := [(61162680564412557,61310060517579817),(332931314204838469,333152384134589358),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRRLRLL : FullHigh.Rule := .corner [⟨⟨69457021682470656,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2600572355457280,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09RRRLRRRRRLRLL : EfficientHigh.check ruleR09RRRLRRRRRLRLL boxR09RRRLRRRRRLRLL = true := by decide +kernel

theorem areaR09RRRLRRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRRLRLL boxR09RRRLRRRRRLRLL).symm.trans geometryR09RRRLRRRRRLRLL) hit

def boxR09RRRLRRRRRLRLR : Box := [(61162680564412557,61310060517579817),(333152384134589358,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRRLRLR : FullHigh.Rule := .corner [⟨⟨813109644668160,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨34639976706042368,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15908292871110656,[12, 0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1713900184020992,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6939587261542144,[12, 0, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6603496020683008,[5, 12, 0, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5439231349860608,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRRRRRLRLR : EfficientHigh.check ruleR09RRRLRRRRRLRLR boxR09RRRLRRRRRLRLR = true := by decide +kernel

theorem areaR09RRRLRRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRRLRLR boxR09RRRLRRRRRLRLR).symm.trans geometryR09RRRLRRRRRLRLR) hit

theorem areaR09RRRLRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRRRRLRL 1 hit with left | right
  · exact areaR09RRRLRRRRRLRLL p w left
  · exact areaR09RRRLRRRRRLRLR p w right

def boxR09RRRLRRRRRLRR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4421398595017775,4863538454519552),(-1529829446271345,-1359848396685640),(-3296353452258494,-3229080932824647),(-5099431487571148,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLRRRRRLRR : EfficientHigh.check ruleR09RRRLRRRRRLRR boxR09RRRLRRRRRLRR = true := by decide +kernel

theorem areaR09RRRLRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRRLRR boxR09RRRLRRRRRLRR).symm.trans geometryR09RRRLRRRRRLRR) hit

theorem areaR09RRRLRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRRRRLR 5 hit with left | right
  · exact areaR09RRRLRRRRRLRL p w left
  · exact areaR09RRRLRRRRRLRR p w right

theorem areaR09RRRLRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRRRRL 4 hit with left | right
  · exact areaR09RRRLRRRRRLL p w left
  · exact areaR09RRRLRRRRRLR p w right

def boxR09RRRLRRRRRR : Box := [(61162680564412557,61310060517579817),(332931314204838469,333373454064340247),(4863538454519552,5305678314021330),(-1529829446271345,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRLRRRRRR : FullHigh.Rule := .corner [⟨⟨43871569040463104,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨21306175340818432,[9, 2, 7, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨6879849656646400,[0, 9, 2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR09RRRLRRRRRR : EfficientHigh.check ruleR09RRRLRRRRRR boxR09RRRLRRRRRR = true := by decide +kernel

theorem areaR09RRRLRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLRRRRRR boxR09RRRLRRRRRR).symm.trans geometryR09RRRLRRRRRR) hit

theorem areaR09RRRLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRRRR 2 hit with left | right
  · exact areaR09RRRLRRRRRL p w left
  · exact areaR09RRRLRRRRRR p w right

theorem areaR09RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRRR 3 hit with left | right
  · exact areaR09RRRLRRRRL p w left
  · exact areaR09RRRLRRRRR p w right

theorem areaR09RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRRR 7 hit with left | right
  · exact areaR09RRRLRRRL p w left
  · exact areaR09RRRLRRRR p w right

theorem areaR09RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLRR 0 hit with left | right
  · exact areaR09RRRLRRL p w left
  · exact areaR09RRRLRRR p w right

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLR 1 hit with left | right
  · exact areaR09RRRLRL p w left
  · exact areaR09RRRLRR p w right

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 2 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 6 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 0 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : tailAdaptiveView.lookup (513,7340,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR10L : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR10LL : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3296353452258494),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨18352189641728512,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4868592555848192,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2545272329406720,[1, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28588184295562496,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12842208742181376,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861146473200640,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR10LRL : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2039772595028460,-1699810495857050),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨18352189641728512,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4868592555848192,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2545272329406720,[1, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28588184295562496,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12842208742181376,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861146473200640,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit

def boxR10LRR : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1699810495857050,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR10LRRL : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR10LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LRRL : EfficientHigh.check ruleR10LRRL boxR10LRRL = true := by decide +kernel

theorem areaR10LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRL boxR10LRRL).symm.trans geometryR10LRRL) hit

def boxR10LRRR : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1699810495857050,-1359848396685640),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR10LRRR : FullHigh.Rule := .corner [⟨⟨18352189641728512,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4868592555848192,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2545272329406720,[1, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28588184295562496,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12842208742181376,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861146473200640,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] (.branch (2,1) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR10LRRR : EfficientHigh.check ruleR10LRRR boxR10LRRR = true := by decide +kernel

theorem areaR10LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRR boxR10LRRR).symm.trans geometryR10LRRR) hit

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRR 2 hit with left | right
  · exact areaR10LRRL p w left
  · exact areaR10LRRR p w right

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-2039772595028460,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨18352189641728512,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4868592555848192,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨2545272329406720,[1, 8, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28588184295562496,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12842208742181376,[12, 0, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4861146473200640,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : tailAdaptiveView.lookup (513,7342,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4574531321501583,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR11L : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4574531321501583,-4439986282633889),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨10986397774760960,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15595230380755968,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3868377157566976,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25514886385811968,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16092702339032064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR11RL : Box := [(61015300611245298,61162680564412557),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨10986397774760960,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15595230380755968,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3868377157566976,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25514886385811968,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16092702339032064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(61162680564412557,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR11RRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2379734694199870,-2209753644614165),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨10986397774760960,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15595230380755968,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3868377157566976,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25514886385811968,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16092702339032064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-2209753644614165,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR11RRRL : Box := [(61162680564412557,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-2209753644614165,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR11RRRL : FullHigh.Rule := .corner [⟨⟨10986397774760960,[7, 1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15595230380755968,[10, 1, 11, 4, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3868377157566976,[7, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25514886385811968,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16092702339032064,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RRRL : EfficientHigh.check ruleR11RRRL boxR11RRRL = true := by decide +kernel

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRL boxR11RRRL).symm.trans geometryR11RRRL) hit

def boxR11RRRR : Box := [(61162680564412557,61310060517579817),(333373454064340247,334257733783343802),(4421398595017775,5305678314021330),(-2209753644614165,-2039772595028460),(-3767261088295421,-3229080932824647),(-5439393586742557,-4759469388399738),(-4439986282633889,-4305441243766195),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR11RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11RRRR : EfficientHigh.check ruleR11RRRR boxR11RRRR = true := by decide +kernel

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRR boxR11RRRR).symm.trans geometryR11RRRR) hit

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 2 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : tailAdaptiveView.lookup (513,7356,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,60131020892241743),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-4170896204898502),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR12L : Box := [(58951981266903670,60131020892241743),(331604894626333137,332047034485834914),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-4170896204898502),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨38945164790265344,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨22034550397091072,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨11077878850571520,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(58951981266903670,60131020892241743),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-4170896204898502),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]

def boxR12RL : Box := [(58951981266903670,60131020892241743),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-4170896204898502),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨17341942615372032,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨22176237556249088,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨32539413866306816,[7, 1, 5, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(58951981266903670,60131020892241743),(332047034485834914,332489174345336692),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-4170896204898502),(-1019886297514230,-679924198342820),(-1076360310941549,-538180155470775)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨38945164790265344,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨22034550397091072,[0, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨11077878850571520,[5, 0, 6, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : tailAdaptiveView.lookup (513,7371,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR13L : Box := [(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR13LL : Box := [(60720540704910780,61015300611245298),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨25472716185014272,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4395643814397952,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4713393487954688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6278054889426688,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31197785661134336,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR13LRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨25472716185014272,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4395643814397952,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4713393487954688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6278054889426688,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31197785661134336,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit

def boxR13LRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def boxR13LRRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5439393586742557,-5099431487571148),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR13LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LRRL : EfficientHigh.check ruleR13LRRL boxR13LRRL = true := by decide +kernel

theorem areaR13LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRL boxR13LRRL).symm.trans geometryR13LRRL) hit

def boxR13LRRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3363625971692341,-3229080932824647),(-5099431487571148,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR13LRRR : FullHigh.Rule := .corner [⟨⟨25472716185014272,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4395643814397952,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4713393487954688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6278054889426688,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31197785661134336,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (0,0) .done (.branch (1,3) .done .done))

theorem geometryR13LRRR : EfficientHigh.check ruleR13LRRR boxR13LRRR = true := by decide +kernel

theorem areaR13LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRRR boxR13LRRR).symm.trans geometryR13LRRR) hit

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRR 5 hit with left | right
  · exact areaR13LRRL p w left
  · exact areaR13LRRR p w right

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 4 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1699810495857050,-1359848396685640),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1359848396685640,-1019886297514230),(-1076360310941549,-538180155470775)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨25472716185014272,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4395643814397952,[5, 12, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4713393487954688,[12, 0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6278054889426688,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31197785661134336,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : tailAdaptiveView.lookup (513,7372,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR14L : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR14RL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-4759469388399738,-4079545190056918),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : tailAdaptiveView.lookup (513,7428,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1869791545442755,-1699810495857050),(-1076360310941549,-538180155470775)]

def boxR15L : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1869791545442755,-1784801020649903),(-1076360310941549,-538180155470775)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3498171010560034,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1784801020649903,-1699810495857050),(-1076360310941549,-538180155470775)]

def boxR15RL : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3498171010560034,-3363625971692341),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1784801020649903,-1699810495857050),(-1076360310941549,-538180155470775)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit

def boxR15RR : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1784801020649903,-1699810495857050),(-1076360310941549,-538180155470775)]

def boxR15RRL : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1784801020649903,-1699810495857050),(-1076360310941549,-807270233206162)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit

def boxR15RRR : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR15RRRL : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR15RRRLL : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR15RRRLL : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLL : EfficientHigh.check ruleR15RRRLL boxR15RRRLL = true := by decide +kernel

theorem areaR15RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLL boxR15RRRLL).symm.trans geometryR15RRRLL) hit

def boxR15RRRLR : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR15RRRLRL : Box := [(60720540704910780,61015300611245298),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR15RRRLRL : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRL : EfficientHigh.check ruleR15RRRLRL boxR15RRRLRL = true := by decide +kernel

theorem areaR15RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRL boxR15RRRLRL).symm.trans geometryR15RRRLRL) hit

def boxR15RRRLRR : Box := [(61015300611245298,61310060517579817),(332489174345336692,334257733783343802),(4421398595017775,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR15RRRLRRL : Box := [(61015300611245298,61310060517579817),(332489174345336692,333373454064340247),(4421398595017775,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR15RRRLRRL : FullHigh.Rule := .corner [⟨⟨21512791475356160,[9, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨10403801087786240,[4, 12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨40141001474785536,[9, 2, 1, 5, 12, 0]⟩,.terminal⟩] .done

theorem geometryR15RRRLRRL : EfficientHigh.check ruleR15RRRLRRL boxR15RRRLRRL = true := by decide +kernel

theorem areaR15RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRL boxR15RRRLRRL).symm.trans geometryR15RRRLRRL) hit

def boxR15RRRLRRR : Box := [(61015300611245298,61310060517579817),(333373454064340247,334257733783343802),(4421398595017775,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR15RRRLRRR : FullHigh.Rule := .corner [⟨⟨34481956874572288,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4474680806499072,[2, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15720364970850560,[12, 0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6799356558943744,[4, 12, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10581234827062272,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR15RRRLRRR : EfficientHigh.check ruleR15RRRLRRR boxR15RRRLRRR = true := by decide +kernel

theorem areaR15RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRLRRR boxR15RRRLRRR).symm.trans geometryR15RRRLRRR) hit

theorem areaR15RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLRR 1 hit with left | right
  · exact areaR15RRRLRRL p w left
  · exact areaR15RRRLRRR p w right

theorem areaR15RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRLR 0 hit with left | right
  · exact areaR15RRRLRL p w left
  · exact areaR15RRRLRR p w right

theorem areaR15RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRRL 2 hit with left | right
  · exact areaR15RRRLL p w left
  · exact areaR15RRRLR p w right

def boxR15RRRR : Box := [(60720540704910780,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1784801020649903,-1699810495857050),(-807270233206162,-538180155470775)]

def ruleR15RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15RRRR : EfficientHigh.check ruleR15RRRR boxR15RRRR = true := by decide +kernel

theorem areaR15RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRRR boxR15RRRR).symm.trans geometryR15RRRR) hit

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RRR 6 hit with left | right
  · exact areaR15RRRL p w left
  · exact areaR15RRRR p w right

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 8 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : tailAdaptiveView.lookup (513,7428,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B006
