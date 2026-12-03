import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0737B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(332489174345336692,336026293221350912),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-6996342021120067,-6458161865649292),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 1, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (737,1863,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3229080932824647),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit

def boxR01LR : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10233576991286044),(-13803754795280208,-8610882487532389),(-10878787173485114,-5439393586742557),(-8610882487532389,-727998593141126)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (737,2512,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-14711140768778755,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-194257185463088)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done)) .done)))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (737,2512,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LLLL : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LLLL : FullHigh.Rule := .corner [⟨⟨19665086365211648,[2, 12, 9, 1, 3, 5, 10, 0]⟩,.terminal⟩,⟨⟨45443526054025472,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨6948981618690816,[0, 2, 12, 9, 1, 3, 10]⟩,.terminal⟩] (.branch (1,1) (.branch (2,3) .done .done) .done)

theorem geometryR03LLLL : EfficientHigh.check ruleR03LLLL boxR03LLLL = true := by decide +kernel

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLL boxR03LLLL).symm.trans geometryR03LLLL) hit

def boxR03LLLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 10, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR03LLLR : EfficientHigh.check ruleR03LLLR boxR03LLLR = true := by decide +kernel

theorem areaR03LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLR boxR03LLLR).symm.trans geometryR03LLLR) hit

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLL 8 hit with left | right
  · exact areaR03LLLL p w left
  · exact areaR03LLLR p w right

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 0 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-608644556104523),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (737,2512,6,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,16613987271816530),(-7750006088105622,-3238709268539993),(-10878787173485114,-5439393586742557),(-8610882487532389,-3857771191014580)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 3, 5, 4, 10]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (737,2512,11,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,-868965584933465)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 3, 5, 4, 10, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (737,2512,12,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(10878787173485113,19962099423656488),(-8610882487532389,-1725331178973458),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 7, 1, 8, 3, 5, 4, 10]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (737,2512,13,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LRLL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 12, 9, 1, 3, 4, 10, 11]⟩,(.cut 1 6 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07LRLL : EfficientHigh.check ruleR07LRLL boxR07LRLL = true := by decide +kernel

theorem areaR07LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLL boxR07LRLL).symm.trans geometryR07LRLL) hit

def boxR07LRLR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LRLRL : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LRLRLL : Box := [(68384298269608258,69563337894946331),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07LRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LRLRLL : EfficientHigh.check ruleR07LRLRLL boxR07LRLRLL = true := by decide +kernel

theorem areaR07LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRLL boxR07LRLRLL).symm.trans geometryR07LRLRLL) hit

def boxR07LRLRLR : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def boxR07LRLRLRL : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4854208821528962)]

def boxR07LRLRLRLL : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-12060346167402485),(-5439393586742557,0),(-8610882487532389,-4854208821528962)]

def ruleR07LRLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRLRLL : EfficientHigh.check ruleR07LRLRLRLL boxR07LRLRLRLL = true := by decide +kernel

theorem areaR07LRLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRLRLL boxR07LRLRLRLL).symm.trans geometryR07LRLRLRLL) hit

def boxR07LRLRLRLR : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-12060346167402485,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4854208821528962)]

def ruleR07LRLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07LRLRLRLR : EfficientHigh.check ruleR07LRLRLRLR boxR07LRLRLRLR = true := by decide +kernel

theorem areaR07LRLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRLRLR boxR07LRLRLRLR).symm.trans geometryR07LRLRLRLR) hit

theorem areaR07LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRLRL 6 hit with left | right
  · exact areaR07LRLRLRLL p w left
  · exact areaR07LRLRLRLR p w right

def boxR07LRLRLRR : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-4854208821528962,-1097535155525534)]

def boxR07LRLRLRRL : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-15509809847272580,-12060346167402485),(-5439393586742557,0),(-4854208821528962,-1097535155525534)]

def ruleR07LRLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 9, 1, 3, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07LRLRLRRL : EfficientHigh.check ruleR07LRLRLRRL boxR07LRLRLRRL = true := by decide +kernel

theorem areaR07LRLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRLRRL boxR07LRLRLRRL).symm.trans geometryR07LRLRLRRL) hit

def boxR07LRLRLRRR : Box := [(69563337894946331,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(5439393586742556,10878787173485113),(-12060346167402485,-8610882487532389),(-5439393586742557,0),(-4854208821528962,-1097535155525534)]

def ruleR07LRLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR07LRLRLRRR : EfficientHigh.check ruleR07LRLRLRRR boxR07LRLRLRRR = true := by decide +kernel

theorem areaR07LRLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRLRRR boxR07LRLRLRRR).symm.trans geometryR07LRLRLRRR) hit

theorem areaR07LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRLRR 6 hit with left | right
  · exact areaR07LRLRLRRL p w left
  · exact areaR07LRLRLRRR p w right

theorem areaR07LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRLR 8 hit with left | right
  · exact areaR07LRLRLRL p w left
  · exact areaR07LRLRLRR p w right

theorem areaR07LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLRL 0 hit with left | right
  · exact areaR07LRLRLL p w left
  · exact areaR07LRLRLR p w right

def boxR07LRLRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(5439393586742556,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LRLRR : EfficientHigh.check ruleR07LRLRR boxR07LRLRR = true := by decide +kernel

theorem areaR07LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRLRR boxR07LRLRR).symm.trans geometryR07LRLRR) hit

theorem areaR07LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRLR 4 hit with left | right
  · exact areaR07LRLRL p w left
  · exact areaR07LRLRR p w right

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRL 5 hit with left | right
  · exact areaR07LRLL p w left
  · exact areaR07LRLR p w right

def boxR07LRR : Box := [(68384298269608258,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 0 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-15509809847272580,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (737,2543,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def boxR08LRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR08LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 12, 9, 1, 3, 5, 10]⟩,(.cut 3 8 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08LRLL : EfficientHigh.check ruleR08LRLL boxR08LRLL = true := by decide +kernel

theorem areaR08LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLL boxR08LRLL).symm.trans geometryR08LRLL) hit

def boxR08LRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR08LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done)

theorem geometryR08LRLR : EfficientHigh.check ruleR08LRLR boxR08LRLR = true := by decide +kernel

theorem areaR08LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLR boxR08LRLR).symm.trans geometryR08LRLR) hit

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRL 5 hit with left | right
  · exact areaR08LRLL p w left
  · exact areaR08LRLR p w right

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 3 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2165972013426672),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (737,2543,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1716100601177199),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 5, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done .done) .done))) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (737,2543,6,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LRLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10LRLLL : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR10LRLLL : FullHigh.Rule := .corner [⟨⟨61468249514935552,[2, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨5574694445726976,[11, 2, 1, 3, 5, 10]⟩,.terminal⟩,⟨⟨5014650077265408,[11, 2, 12, 1, 3, 10]⟩,.terminal⟩] .done

theorem geometryR10LRLLL : EfficientHigh.check ruleR10LRLLL boxR10LRLLL = true := by decide +kernel

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLL boxR10LRLLL).symm.trans geometryR10LRLLL) hit

def boxR10LRLLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR10LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRLLR : EfficientHigh.check ruleR10LRLLR boxR10LRLLR = true := by decide +kernel

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLR boxR10LRLLR).symm.trans geometryR10LRLLR) hit

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 8 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 3, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)

theorem geometryR10LRLR : EfficientHigh.check ruleR10LRLR boxR10LRLR = true := by decide +kernel

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLR boxR10LRLR).symm.trans geometryR10LRLR) hit

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 5 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1715851281901828),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (737,2543,9,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(10878787173485113,21757574346970226),(-8610882487532389,-2045975943227191),(-10878787173485114,-5439393586742557),(-16150819792315179,-8610882487532389)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 3, 5, 4, 10, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (737,2543,11,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0737B003
