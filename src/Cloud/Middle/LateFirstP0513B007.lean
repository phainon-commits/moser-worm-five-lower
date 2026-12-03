import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0513B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR00L : Box := [(60131020892241743,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨30863655385869568,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨28651036759331328,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨12542901892727040,[12, 0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(60131020892241743,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR00RL : Box := [(60131020892241743,60720540704910780),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨31081889200464896,[12, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3571558298916608,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18320775190125312,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨997633590426112,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨18085737757995008,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR00RRL : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3363625971692341,-3296353452258494),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨31081889200464896,[12, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3571558298916608,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18320775190125312,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨997633590426112,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨18085737757995008,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-679924198342820),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def boxR00RRRL : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1359848396685640,-1019886297514230),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR00RRRL : FullHigh.Rule := .corner [⟨⟨31081889200464896,[12, 0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3571558298916608,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18320775190125312,[12, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨997633590426112,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨18085737757995008,[12, 0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR00RRRL : EfficientHigh.check ruleR00RRRL boxR00RRRL = true := by decide +kernel

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRL boxR00RRRL).symm.trans geometryR00RRRL) hit

def boxR00RRRR : Box := [(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,4421398595017775),(-1019886297514230,-679924198342820),(-3296353452258494,-3229080932824647),(-5439393586742557,-4759469388399738),(-4305441243766195,-3767261088295421),(-1699810495857050,-1359848396685640),(-538180155470775,-470907636036929)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨15540261603760384,[12, 0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨34108460155047936,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨22408872279119616,[12, 0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 3 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 4 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : tailAdaptiveView.lookup (513,7432,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]

def boxR01L : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]

def boxR01RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,0)]

def boxR01RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR01RLLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR01RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLL : EfficientHigh.check ruleR01RLLL boxR01RLLL = true := by decide +kernel

theorem areaR01RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLL boxR01RLLL).symm.trans geometryR01RLLL) hit

def boxR01RLLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR01RLLRL : Box := [(60131020892241743,60720540704910780),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR01RLLRL : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLRL : EfficientHigh.check ruleR01RLLRL boxR01RLLRL = true := by decide +kernel

theorem areaR01RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRL boxR01RLLRL).symm.trans geometryR01RLLRL) hit

def boxR01RLLRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR01RLLRRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-509943148757115),(-1076360310941549,-538180155470775)]

def boxR01RLLRRLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-509943148757115),(-1076360310941549,-807270233206162)]

def ruleR01RLLRRLL : FullHigh.Rule := .corner [⟨⟨26583506946175488,[10, 1, 8, 5, 0, 6, 2]⟩,.terminal⟩,⟨⟨45474087091752448,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RLLRRLL : EfficientHigh.check ruleR01RLLRRLL boxR01RLLRRLL = true := by decide +kernel

theorem areaR01RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRLL boxR01RLLRRLL).symm.trans geometryR01RLLRRLL) hit

def boxR01RLLRRLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-509943148757115),(-807270233206162,-538180155470775)]

def ruleR01RLLRRLR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLRRLR : EfficientHigh.check ruleR01RLLRRLR boxR01RLLRRLR = true := by decide +kernel

theorem areaR01RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRLR boxR01RLLRRLR).symm.trans geometryR01RLLRRLR) hit

theorem areaR01RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRRL 8 hit with left | right
  · exact areaR01RLLRRLL p w left
  · exact areaR01RLLRRLR p w right

def boxR01RLLRRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-509943148757115,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR01RLLRRR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLLRRR : EfficientHigh.check ruleR01RLLRRR boxR01RLLRRR = true := by decide +kernel

theorem areaR01RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLLRRR boxR01RLLRRR).symm.trans geometryR01RLLRRR) hit

theorem areaR01RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLRR 7 hit with left | right
  · exact areaR01RLLRRL p w left
  · exact areaR01RLLRRR p w right

theorem areaR01RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLLR 0 hit with left | right
  · exact areaR01RLLRL p w left
  · exact areaR01RLLRR p w right

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLL 5 hit with left | right
  · exact areaR01RLLL p w left
  · exact areaR01RLLR p w right

def boxR01RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-538180155470775,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 8 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-339962099171410,0),(-1076360310941549,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (513,7455,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]

def boxR02L : Box := [(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]

def boxR02RL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,0)]

def boxR02RLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR02RLLL : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR02RLLLL : Box := [(60131020892241743,60720540704910780),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR02RLLLL : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLLLL : EfficientHigh.check ruleR02RLLLL boxR02RLLLL = true := by decide +kernel

theorem areaR02RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLL boxR02RLLLL).symm.trans geometryR02RLLLL) hit

def boxR02RLLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def boxR02RLLLRL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-509943148757115),(-1076360310941549,-538180155470775)]

def boxR02RLLLRLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-509943148757115),(-1076360310941549,-807270233206162)]

def boxR02RLLLRLLL : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(-679924198342820,-509943148757115),(-1076360310941549,-807270233206162)]

def ruleR02RLLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLLLRLLL : EfficientHigh.check ruleR02RLLLRLLL boxR02RLLLRLLL = true := by decide +kernel

theorem areaR02RLLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLLL boxR02RLLLRLLL).symm.trans geometryR02RLLLRLLL) hit

def boxR02RLLLRLLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,-509943148757115),(-1076360310941549,-807270233206162)]

def ruleR02RLLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RLLLRLLR : EfficientHigh.check ruleR02RLLLRLLR boxR02RLLLRLLR = true := by decide +kernel

theorem areaR02RLLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLLR boxR02RLLLRLLR).symm.trans geometryR02RLLLRLLR) hit

theorem areaR02RLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRLL 6 hit with left | right
  · exact areaR02RLLLRLLL p w left
  · exact areaR02RLLLRLLR p w right

def boxR02RLLLRLR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,-509943148757115),(-807270233206162,-538180155470775)]

def ruleR02RLLLRLR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLLLRLR : EfficientHigh.check ruleR02RLLLRLR boxR02RLLLRLR = true := by decide +kernel

theorem areaR02RLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRLR boxR02RLLLRLR).symm.trans geometryR02RLLLRLR) hit

theorem areaR02RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLRL 8 hit with left | right
  · exact areaR02RLLLRLL p w left
  · exact areaR02RLLLRLR p w right

def boxR02RLLLRR : Box := [(60720540704910780,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-509943148757115,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR02RLLLRR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLLLRR : EfficientHigh.check ruleR02RLLLRR boxR02RLLLRR = true := by decide +kernel

theorem areaR02RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLLRR boxR02RLLLRR).symm.trans geometryR02RLLLRR) hit

theorem areaR02RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLLR 7 hit with left | right
  · exact areaR02RLLLRL p w left
  · exact areaR02RLLLRR p w right

theorem areaR02RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLLL 0 hit with left | right
  · exact areaR02RLLLL p w left
  · exact areaR02RLLLR p w right

def boxR02RLLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-1076360310941549,-538180155470775)]

def ruleR02RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RLLR : EfficientHigh.check ruleR02RLLR boxR02RLLR = true := by decide +kernel

theorem areaR02RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLLR boxR02RLLR).symm.trans geometryR02RLLR) hit

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLL 5 hit with left | right
  · exact areaR02RLLL p w left
  · exact areaR02RLLR p w right

def boxR02RLR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,-339962099171410),(-538180155470775,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-339962099171410,0),(-1076360310941549,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨29048753780663296,[2, 10, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29447589045936128,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13561251211328512,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (513,7455,5,0) = some boxR02 := by native_decide

def boxR03 : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,5305678314021330),(-679924198342820,0),(-3632474476343715,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR03L : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4421398595017775,4863538454519552),(-679924198342820,0),(-3632474476343715,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(60720540704910780,61310060517579817),(334257733783343802,336026293221350912),(4863538454519552,5305678314021330),(-679924198342820,0),(-3632474476343715,-3229080932824647),(-5439393586742557,-4759469388399738),(-3767261088295421,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (513,7482,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-3229080932824647,-2690900777353873),(-8159090380113836,-7479166181771017),(-3229080932824647,-2636857581825425),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (513,7546,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4759469388399738,-4419507289228328),(-2421810699618486,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 8, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩] (.branch (1,1) (.branch (1,3) (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done) .done)

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (513,7580,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(60720540704910780,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2690900777353873,-2421810699618486),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-538180155470775)]

def boxR06L : Box := [(60720540704910780,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2690900777353873,-2421810699618486),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-2039772595028460,-1699810495857050),(-807270233206162,-672725194338469)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨14239325182663936,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨36349774814438144,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18611906658931200,[10, 1, 8, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨2856587381894656,[10, 1, 8, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(60720540704910780,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2690900777353873,-2421810699618486),(-6799241983428197,-6119317785085377),(-3767261088295421,-3229080932824647),(-2039772595028460,-1699810495857050),(-672725194338469,-538180155470775)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (513,7584,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4419507289228328,-4079545190056918),(-2421810699618486,-2152720621883098),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨18519418376065024,[10, 1, 8, 5, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨16676957420418048,[10, 1, 11, 3, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨18425324268211712,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨18435893973233152,[10, 1, 5, 0, 9, 6, 2]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (513,7592,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-4079545190056918,-3399620991714099),(-3229080932824647,-2690900777353873),(-7479166181771017,-6799241983428197),(-3229080932824647,-2690900777353873),(-2719696793371279,-2039772595028460),(-538180155470775,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨24643118090287104,[12, 0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨21662992764548864,[1, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨14655645849952512,[2, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨11095837333139456,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (513,7606,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]

def boxR09L : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-1076360310941549,-807270233206162)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨25439712184680192,[10, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20455622368677888,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18985665071490560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7176594413079296,[10, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-807270233206162,-538180155470775)]

def boxR09RL : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-807270233206162,-672725194338469)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨25439712184680192,[10, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20455622368677888,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18985665071490560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7176594413079296,[10, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]

def boxR09RRL : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2421810699618486),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]

def boxR09RRLL : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2421810699618486),(-8159090380113836,-7479166181771017),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]

def ruleR09RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLL : EfficientHigh.check ruleR09RRLL boxR09RRLL = true := by decide +kernel

theorem areaR09RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLL boxR09RRLL).symm.trans geometryR09RRLL) hit

def boxR09RRLR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2690900777353873,-2421810699618486),(-7479166181771017,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]

def ruleR09RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRLR : EfficientHigh.check ruleR09RRLR boxR09RRLR = true := by decide +kernel

theorem areaR09RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRLR boxR09RRLR).symm.trans geometryR09RRLR) hit

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRL 5 hit with left | right
  · exact areaR09RRLL p w left
  · exact areaR09RRLR p w right

def boxR09RRR : Box := [(60131020892241743,61310060517579817),(334257733783343802,336026293221350912),(3537118876014220,4421398595017775),(-3399620991714099,-2719696793371279),(-2421810699618486,-2152720621883098),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2039772595028460,-1359848396685640),(-672725194338469,-538180155470775)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨25439712184680192,[10, 1, 11, 5, 12, 0, 9, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20455622368677888,[12, 0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18985665071490560,[12, 0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7176594413079296,[10, 1, 11, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (513,7639,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def boxR10L : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-3059658892542689,-2889677842956984),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨12152566397296128,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17253291758178560,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨15933479165313536,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26718256717139712,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def boxR10RL : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-538180155470775,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨9248373558803200,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨48467837179074560,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨14341383300050176,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(61015300611245298,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1274857871892788,-1189867347099935),(-538180155470775,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨12152566397296128,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17253291758178560,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨15933479165313536,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26718256717139712,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : tailAdaptiveView.lookup (513,7690,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-3059658892542689,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def boxR11L : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-3059658892542689,-2889677842956984),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨12152566397296128,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨17253291758178560,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨15933479165313536,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26718256717139712,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1189867347099935),(-538180155470775,0)]

def boxR11RL : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-538180155470775,0)]

def boxR11RLL : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5354403061949705),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-538180155470775,0)]

def boxR11RLLL : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5354403061949705),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-538180155470775,-269090077735388)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨25067530269614848,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨26221203024009216,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨2932136302611200,[0, 2, 7, 10, 1, 11, 4, 12]⟩,.terminal⟩,⟨⟨17836724441692672,[4, 12, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5354403061949705),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-269090077735388,0)]

def ruleR11RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,.terminal⟩] .done

theorem geometryR11RLLR : EfficientHigh.check ruleR11RLLR boxR11RLLR = true := by decide +kernel

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLR boxR11RLLR).symm.trans geometryR11RLLR) hit

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 8 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5354403061949705,-5269412537156853),(-4305441243766195,-3767261088295421),(-1359848396685640,-1274857871892788),(-538180155470775,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨21939672334623232,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨13602791651898880,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨27191259372321024,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨9323870679084800,[7, 1, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(61015300611245298,61310060517579817),(334257733783343802,335142013502347357),(3537118876014220,4421398595017775),(-2889677842956984,-2719696793371279),(-3229080932824647,-2690900777353873),(-5439393586742557,-5269412537156853),(-4305441243766195,-3767261088295421),(-1274857871892788,-1189867347099935),(-538180155470775,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨20302328984302080,[0, 2, 7, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨19869995470647040,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨26405299365814784,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨5479970217164032,[7, 1, 11, 4, 12, 0, 6, 2]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : tailAdaptiveView.lookup (513,7690,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(59541501079572706,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def boxR12L : Box := [(59541501079572706,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def boxR12LL : Box := [(59541501079572706,59836260985907224),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨45227464446519808,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26830129591408128,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def boxR12LRL : Box := [(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨45227464446519808,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26830129591408128,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def boxR12LRRL : Box := [(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def ruleR12LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRL : EfficientHigh.check ruleR12LRRL boxR12LRRL = true := by decide +kernel

theorem areaR12LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRL boxR12LRRL).symm.trans geometryR12LRRL) hit

def boxR12LRRR : Box := [(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def ruleR12LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRR : EfficientHigh.check ruleR12LRRR boxR12LRRR = true := by decide +kernel

theorem areaR12LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRR boxR12LRRR).symm.trans geometryR12LRRR) hit

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRR 5 hit with left | right
  · exact areaR12LRRL p w left
  · exact areaR12LRRR p w right

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 4 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(59541501079572706,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2209753644614165,-2039772595028460),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨45227464446519808,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26830129591408128,[0, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (513,7707,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2209753644614165,-2039772595028460),(-538180155470775,0)]

def boxR13L : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2209753644614165,-2124763119821313),(-538180155470775,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨5836010998244096,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨25700595795768832,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨35235008711549440,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨5285978532365568,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxR13RLLLLLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3647653840889664),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLLLLL : FullHigh.Rule := .corner [⟨⟨27563720090193152,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨11786634230415360,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨32707239717319424,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLLLLL : EfficientHigh.check ruleR13RLLLLLL boxR13RLLLLLL = true := by decide +kernel

theorem areaR13RLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLLLL boxR13RLLLLLL).symm.trans geometryR13RLLLLLL) hit

def boxR13RLLLLLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3647653840889664,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLLLLR : FullHigh.Rule := .corner [⟨⟨27981051564578816,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨15790792804171008,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨28285749669178112,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLLLLLR : EfficientHigh.check ruleR13RLLLLLR boxR13RLLLLLR = true := by decide +kernel

theorem areaR13RLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLLLR boxR13RLLLLLR).symm.trans geometryR13RLLLLLR) hit

theorem areaR13RLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLLLL 2 hit with left | right
  · exact areaR13RLLLLLL p w left
  · exact areaR13RLLLLLR p w right

def boxR13RLLLLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleR13RLLLLR : FullHigh.Rule := .corner [⟨⟨27569629888288000,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨11762719052172288,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨32725245097467648,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLLLR : EfficientHigh.check ruleR13RLLLLR boxR13RLLLLR = true := by decide +kernel

theorem areaR13RLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLLR boxR13RLLLLR).symm.trans geometryR13RLLLLR) hit

theorem areaR13RLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLLL 7 hit with left | right
  · exact areaR13RLLLLL p w left
  · exact areaR13RLLLLR p w right

def boxR13RLLLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLLRL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxR13RLLLRLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxR13RLLLRLLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2421810699618486),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLLRLLL : EfficientHigh.check ruleR13RLLLRLLL boxR13RLLLRLLL = true := by decide +kernel

theorem areaR13RLLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLRLLL boxR13RLLLRLLL).symm.trans geometryR13RLLLRLLL) hit

def boxR13RLLLRLLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2421810699618486,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLLRLLR : EfficientHigh.check ruleR13RLLLRLLR boxR13RLLLRLLR = true := by decide +kernel

theorem areaR13RLLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLRLLR boxR13RLLLRLLR).symm.trans geometryR13RLLLRLLR) hit

theorem areaR13RLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLLRLL 4 hit with left | right
  · exact areaR13RLLLRLLL p w left
  · exact areaR13RLLLRLLR p w right

def boxR13RLLLRLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2549715743785575,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLLRLR : FullHigh.Rule := .corner [⟨⟨11009802692842752,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨25655466646607616,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨35392324698477568,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLLLRLR : EfficientHigh.check ruleR13RLLLRLR boxR13RLLLRLR = true := by decide +kernel

theorem areaR13RLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLRLR boxR13RLLLRLR).symm.trans geometryR13RLLLRLR) hit

theorem areaR13RLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLLRL 3 hit with left | right
  · exact areaR13RLLLRLL p w left
  · exact areaR13RLLLRLR p w right

def boxR13RLLLRR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5779355685913967),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleR13RLLLRR : FullHigh.Rule := .corner [⟨⟨21257337127595520,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨37154089993166848,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨13646166917165568,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLLRR : EfficientHigh.check ruleR13RLLLRR boxR13RLLLRR = true := by decide +kernel

theorem areaR13RLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLLRR boxR13RLLLRR).symm.trans geometryR13RLLLRR) hit

theorem areaR13RLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLLR 7 hit with left | right
  · exact areaR13RLLLRL p w left
  · exact areaR13RLLLRR p w right

theorem areaR13RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLL 1 hit with left | right
  · exact areaR13RLLLL p w left
  · exact areaR13RLLLR p w right

def boxR13RLLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLRL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLRLL : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLRLL : FullHigh.Rule := .corner [⟨⟨41434341162247424,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨21869965727008768,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨8753287148671744,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLLRLL : EfficientHigh.check ruleR13RLLRLL boxR13RLLRLL = true := by decide +kernel

theorem areaR13RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRLL boxR13RLLRLL).symm.trans geometryR13RLLRLL) hit

def boxR13RLLRLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332268104415585803),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleR13RLLRLR : FullHigh.Rule := .corner [⟨⟨28001518417661184,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨11946986430931456,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨32109089189335296,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLRLR : EfficientHigh.check ruleR13RLLRLR boxR13RLLRLR = true := by decide +kernel

theorem areaR13RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRLR boxR13RLLRLR).symm.trans geometryR13RLLRLR) hit

theorem areaR13RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLRL 7 hit with left | right
  · exact areaR13RLLRLL p w left
  · exact areaR13RLLRLR p w right

def boxR13RLLRR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def boxR13RLLRRL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxR13RLLRRLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def boxR13RLLRRLLL : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2690900777353873,-2421810699618486),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLRRLLL : EfficientHigh.check ruleR13RLLRRLLL boxR13RLLRRLLL = true := by decide +kernel

theorem areaR13RLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRRLLL boxR13RLLRRLLL).symm.trans geometryR13RLLRRLLL) hit

def boxR13RLLRRLLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2549715743785575),(-2421810699618486,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLRRLLR : EfficientHigh.check ruleR13RLLRRLLR boxR13RLLRRLLR = true := by decide +kernel

theorem areaR13RLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRRLLR boxR13RLLRRLLR).symm.trans geometryR13RLLRRLLR) hit

theorem areaR13RLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLRRLL 4 hit with left | right
  · exact areaR13RLLRRLLL p w left
  · exact areaR13RLLRRLLR p w right

def boxR13RLLRRLR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2549715743785575,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2082267857424887),(-538180155470775,0)]

def ruleR13RLLRRLR : FullHigh.Rule := .corner [⟨⟨11009802692842752,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨25655466646607616,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨35392324698477568,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLLRRLR : EfficientHigh.check ruleR13RLLRRLR boxR13RLLRRLR = true := by decide +kernel

theorem areaR13RLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRRLR boxR13RLLRRLR).symm.trans geometryR13RLLRRLR) hit

theorem areaR13RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLRRL 3 hit with left | right
  · exact areaR13RLLRRLL p w left
  · exact areaR13RLLRRLR p w right

def boxR13RLLRRR : Box := [(60131020892241743,61310060517579817),(332268104415585803,332489174345336692),(3537118876014220,3758188805765108),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-5779355685913967,-5439393586742557),(-3229080932824647,-2690900777353873),(-2082267857424887,-2039772595028460),(-538180155470775,0)]

def ruleR13RLLRRR : FullHigh.Rule := .corner [⟨⟨27942931002537728,[0, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨11921989820281088,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨32192673215109120,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RLLRRR : EfficientHigh.check ruleR13RLLRRR boxR13RLLRRR = true := by decide +kernel

theorem areaR13RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLLRRR boxR13RLLRRR).symm.trans geometryR13RLLRRR) hit

theorem areaR13RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLRR 7 hit with left | right
  · exact areaR13RLLRRL p w left
  · exact areaR13RLLRRR p w right

theorem areaR13RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLLR 1 hit with left | right
  · exact areaR13RLLRL p w left
  · exact areaR13RLLRR p w right

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RLL 5 hit with left | right
  · exact areaR13RLLL p w left
  · exact areaR13RLLR p w right

def boxR13RLR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3758188805765108,3979258735515997),(-2719696793371279,-2379734694199870),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨14759398695033856,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨14278067736451840,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨43020127606442240,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 2 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(60131020892241743,61310060517579817),(332047034485834914,332489174345336692),(3537118876014220,3979258735515997),(-2379734694199870,-2039772595028460),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-2124763119821313,-2039772595028460),(-538180155470775,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨5678136486903552,[1, 5, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨25610681911279104,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨35266460323333376,[12, 0, 9, 2, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨5502315316411904,[0, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : tailAdaptiveView.lookup (513,7714,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def boxR14LLL : Box := [(58951981266903670,61310060517579817),(337794852659358022,338236992518859799),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def boxR14LLLL : Box := [(58951981266903670,61310060517579817),(337794852659358022,338236992518859799),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def ruleR14LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLLL : EfficientHigh.check ruleR14LLLL boxR14LLLL = true := by decide +kernel

theorem areaR14LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLL boxR14LLLL).symm.trans geometryR14LLLL) hit

def boxR14LLLR : Box := [(58951981266903670,61310060517579817),(337794852659358022,338236992518859799),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def ruleR14LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,3) .done .done)))

theorem geometryR14LLLR : EfficientHigh.check ruleR14LLLR boxR14LLLR = true := by decide +kernel

theorem areaR14LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLLR boxR14LLLR).symm.trans geometryR14LLLR) hit

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLL 4 hit with left | right
  · exact areaR14LLLL p w left
  · exact areaR14LLLR p w right

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(338236992518859799,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def boxR14LLRL : Box := [(58951981266903670,61310060517579817),(338236992518859799,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def ruleR14LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR14LLRL : EfficientHigh.check ruleR14LLRL boxR14LLRL = true := by decide +kernel

theorem areaR14LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRL boxR14LLRL).symm.trans geometryR14LLRL) hit

def boxR14LLRR : Box := [(58951981266903670,61310060517579817),(338236992518859799,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2690900777353873,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,0)]

def ruleR14LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LLRR : EfficientHigh.check ruleR14LLRR boxR14LLRR = true := by decide +kernel

theorem areaR14LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLRR boxR14LLRR).symm.trans geometryR14LLRR) hit

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LLR 4 hit with left | right
  · exact areaR14LLRL p w left
  · exact areaR14LLRR p w right

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 1 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,61310060517579817),(337794852659358022,338679132378361577),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(338679132378361577,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR14RL : Box := [(58951981266903670,61310060517579817),(338679132378361577,339121272237863355),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def boxR14RLL : Box := [(58951981266903670,61310060517579817),(338679132378361577,339121272237863355),(3537118876014220,4421398595017775),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done)

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit

def boxR14RLR : Box := [(58951981266903670,61310060517579817),(338679132378361577,339121272237863355),(4421398595017775,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(58951981266903670,61310060517579817),(339121272237863355,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (513,7726,24,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-3229080932824647,-2152720621883098),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨23497729096749568,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨35023414289324288,[6, 2, 1, 8, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨13536450651854080,[6, 2, 10, 1, 8, 4, 5, 0]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (513,7726,25,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0513B007
