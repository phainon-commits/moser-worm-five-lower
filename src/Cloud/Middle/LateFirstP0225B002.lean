import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0225B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨43450448462941696,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨20201062592692992,[0, 2, 3, 7, 10]⟩,.terminal⟩,⟨⟨8406082982293248,[0, 11, 2, 3, 7]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (225,1154,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨39009499839827456,[7, 0, 8, 2, 5, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33048094198100480,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (225,1154,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR02LLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 12, 9, 1, 3, 7, 10]⟩,(.cut 3 8 true (.side 12 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 5, 1, 3, 7, 10]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(63668139768255964,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 0 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-444477180759793),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (225,1194,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03LLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03LLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03LLLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR03LLLLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4349421235999274),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LLLLLLL : EfficientHigh.check ruleR03LLLLLLL boxR03LLLLLLL = true := by decide +kernel

theorem areaR03LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLLL boxR03LLLLLLL).symm.trans geometryR03LLLLLLL) hit

def boxR03LLLLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4349421235999274,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 6, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLLLLLR : EfficientHigh.check ruleR03LLLLLLR boxR03LLLLLLR = true := by decide +kernel

theorem areaR03LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLLR boxR03LLLLLLR).symm.trans geometryR03LLLLLLR) hit

theorem areaR03LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLLLL 6 hit with left | right
  · exact areaR03LLLLLLL p w left
  · exact areaR03LLLLLLR p w right

def boxR03LLLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LLLLLR : EfficientHigh.check ruleR03LLLLLR boxR03LLLLLR = true := by decide +kernel

theorem areaR03LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLLR boxR03LLLLLR).symm.trans geometryR03LLLLLR) hit

theorem areaR03LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLLL 3 hit with left | right
  · exact areaR03LLLLLL p w left
  · exact areaR03LLLLLR p w right

def boxR03LLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR03LLLLR : EfficientHigh.check ruleR03LLLLR boxR03LLLLR = true := by decide +kernel

theorem areaR03LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLLLR boxR03LLLLR).symm.trans geometryR03LLLLR) hit

theorem areaR03LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LLLL 4 hit with left | right
  · exact areaR03LLLLL p w left
  · exact areaR03LLLLR p w right

def boxR03LLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-4305441243766195,0)]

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

def boxR03LLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 3, 7, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))) .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(63668139768255964,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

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

def boxR03R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87959984466158),(-5439393586742557,0),(-8610882487532389,0)]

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

theorem source_R03 : stationaryView.lookup (225,1194,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04LL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(63668139768255964,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 0 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87766149538196),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (225,1194,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LLLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR05LLLLLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4349411508224079),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 2, 5, 12, 1, 3, 4, 10]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLLLLL : EfficientHigh.check ruleR05LLLLLLL boxR05LLLLLLL = true := by decide +kernel

theorem areaR05LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLLLL boxR05LLLLLLL).symm.trans geometryR05LLLLLLL) hit

def boxR05LLLLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4349411508224079,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 1, 3, 6, 7, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLLLLR : EfficientHigh.check ruleR05LLLLLLR boxR05LLLLLLR = true := by decide +kernel

theorem areaR05LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLLLR boxR05LLLLLLR).symm.trans geometryR05LLLLLLR) hit

theorem areaR05LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLLLL 6 hit with left | right
  · exact areaR05LLLLLLL p w left
  · exact areaR05LLLLLLR p w right

def boxR05LLLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLLLLR : EfficientHigh.check ruleR05LLLLLR boxR05LLLLLR = true := by decide +kernel

theorem areaR05LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLLR boxR05LLLLLR).symm.trans geometryR05LLLLLR) hit

theorem areaR05LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLLL 3 hit with left | right
  · exact areaR05LLLLLL p w left
  · exact areaR05LLLLLR p w right

def boxR05LLLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLLLR : EfficientHigh.check ruleR05LLLLR boxR05LLLLR = true := by decide +kernel

theorem areaR05LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLLR boxR05LLLLR).symm.trans geometryR05LLLLR) hit

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLL 4 hit with left | right
  · exact areaR05LLLLL p w left
  · exact areaR05LLLLR p w right

def boxR05LLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LLLRL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LLLRLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05LLLRLLL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4349411508224079),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05LLLRLLL : EfficientHigh.check ruleR05LLLRLLL boxR05LLLRLLL = true := by decide +kernel

theorem areaR05LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLL boxR05LLLRLLL).symm.trans geometryR05LLLRLLL) hit

def boxR05LLLRLLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,8839014578456653),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4349411508224079,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 3, 6, 7, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,0) (.branch (1,0) (.branch (2,1) .done .done) .done) .done)) .done)

theorem geometryR05LLLRLLR : EfficientHigh.check ruleR05LLLRLLR boxR05LLLRLLR = true := by decide +kernel

theorem areaR05LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLR boxR05LLLRLLR).symm.trans geometryR05LLLRLLR) hit

theorem areaR05LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRLL 6 hit with left | right
  · exact areaR05LLLRLLL p w left
  · exact areaR05LLLRLLR p w right

def boxR05LLLRLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8839014578456653,9518938776799473),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLLRLR : EfficientHigh.check ruleR05LLLRLR boxR05LLLRLR = true := by decide +kernel

theorem areaR05LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLR boxR05LLLRLR).symm.trans geometryR05LLLRLR) hit

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRL 3 hit with left | right
  · exact areaR05LLLRLL p w left
  · exact areaR05LLLRLR p w right

def boxR05LLLRR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LLLRR : EfficientHigh.check ruleR05LLLRR boxR05LLLRR = true := by decide +kernel

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRR boxR05LLLRR).symm.trans geometryR05LLLRR) hit

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 4 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 8 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05LLRL : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 12, 1, 3, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(61310060517579817,63668139768255964),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRR : EfficientHigh.check ruleR05LLRR boxR05LLRR = true := by decide +kernel

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRR boxR05LLRR).symm.trans geometryR05LLRR) hit

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 8 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(63668139768255964,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 0 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(8159090380113834,9518938776799473),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-87940528915768),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (225,1194,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1734189219008540),(-10878787173485114,-5439393586742557),(-8610882487532389,-1406834451597995)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 8, 2, 5, 1, 3, 7, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (225,1202,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(198078657056796327,212227132560853208),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137949377717646),(-5439393586742557,0),(-8610882487532389,-1097535155525534)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 12, 9, 1, 3, 7, 10, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (225,1202,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LRLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08LRLLL : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR08LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLLL : EfficientHigh.check ruleR08LRLLL boxR08LRLLL = true := by decide +kernel

theorem areaR08LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLL boxR08LRLLL).symm.trans geometryR08LRLLL) hit

def boxR08LRLLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LRLLRL : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LRLLRLL : Box := [(68384298269608258,69563337894946331),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRLLRLL : EfficientHigh.check ruleR08LRLLRLL boxR08LRLLRLL = true := by decide +kernel

theorem areaR08LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLL boxR08LRLLRLL).symm.trans geometryR08LRLLRLL) hit

def boxR08LRLLRLR : Box := [(69563337894946331,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LRLLRLRL : Box := [(69563337894946331,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,219301370312881648),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLLRLRL : EfficientHigh.check ruleR08LRLLRLRL boxR08LRLLRLRL = true := by decide +kernel

theorem areaR08LRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRL boxR08LRLLRLRL).symm.trans geometryR08LRLLRLRL) hit

def boxR08LRLLRLRR : Box := [(69563337894946331,70742377520284405),(84890853024341283,99039328528398163),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LRLLRLRRL : Box := [(69563337894946331,70742377520284405),(84890853024341283,91965090776369723),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR08LRLLRLRRL : EfficientHigh.check ruleR08LRLLRLRRL boxR08LRLLRLRRL = true := by decide +kernel

theorem areaR08LRLLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRRL boxR08LRLLRLRRL).symm.trans geometryR08LRLLRLRRL) hit

def boxR08LRLLRLRRR : Box := [(69563337894946331,70742377520284405),(91965090776369723,99039328528398163),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08LRLLRLRRRL : Box := [(69563337894946331,70742377520284405),(91965090776369723,99039328528398163),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-5667647905360710),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRLLRLRRRL : EfficientHigh.check ruleR08LRLLRLRRRL boxR08LRLLRLRRRL = true := by decide +kernel

theorem areaR08LRLLRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRRRL boxR08LRLLRLRRRL).symm.trans geometryR08LRLLRLRRRL) hit

def boxR08LRLLRLRRRR : Box := [(69563337894946331,70742377520284405),(91965090776369723,99039328528398163),(219301370312881648,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-5667647905360710,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LRLLRLRRRR : EfficientHigh.check ruleR08LRLLRLRRRR boxR08LRLLRLRRRR = true := by decide +kernel

theorem areaR08LRLLRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRLRRRR boxR08LRLLRLRRRR).symm.trans geometryR08LRLLRLRRRR) hit

theorem areaR08LRLLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRLRRR 6 hit with left | right
  · exact areaR08LRLLRLRRRL p w left
  · exact areaR08LRLLRLRRRR p w right

theorem areaR08LRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRLRR 1 hit with left | right
  · exact areaR08LRLLRLRRL p w left
  · exact areaR08LRLLRLRRR p w right

theorem areaR08LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRLR 2 hit with left | right
  · exact areaR08LRLLRLRL p w left
  · exact areaR08LRLLRLRR p w right

theorem areaR08LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLRL 0 hit with left | right
  · exact areaR08LRLLRLL p w left
  · exact areaR08LRLLRLR p w right

def boxR08LRLLRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR08LRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR08LRLLRR : EfficientHigh.check ruleR08LRLLRR boxR08LRLLRR = true := by decide +kernel

theorem areaR08LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLLRR boxR08LRLLRR).symm.trans geometryR08LRLLRR) hit

theorem areaR08LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLLR 4 hit with left | right
  · exact areaR08LRLLRL p w left
  · exact areaR08LRLLRR p w right

theorem areaR08LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRLL 8 hit with left | right
  · exact areaR08LRLLL p w left
  · exact areaR08LRLLR p w right

def boxR08LRLR : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 5, 1, 3, 7, 10]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR08LRLR : EfficientHigh.check ruleR08LRLR boxR08LRLR = true := by decide +kernel

theorem areaR08LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRLR boxR08LRLR).symm.trans geometryR08LRLR) hit

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRL 5 hit with left | right
  · exact areaR08LRLL p w left
  · exact areaR08LRLR p w right

def boxR08LRR : Box := [(68384298269608258,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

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

def boxR08R : Box := [(66026219018932111,70742377520284405),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-2724413323189030),(-5439393586742557,0),(-8610882487532389,0)]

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

theorem source_R08 : stationaryView.lookup (225,1202,4,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09LRL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09LRLL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09LRLLL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLLL : Box := [(68384298269608258,69563337894946331),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRLLLLL : EfficientHigh.check ruleR09LRLLLLL boxR09LRLLLLL = true := by decide +kernel

theorem areaR09LRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLL boxR09LRLLLLL).symm.trans geometryR09LRLLLLL) hit

def boxR09LRLLLLR : Box := [(69563337894946331,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09LRLLLLRL : Box := [(69563337894946331,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-8610882487532389,-4874291633275302),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 3, 4, 10]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LRLLLLRL : EfficientHigh.check ruleR09LRLLLLRL boxR09LRLLLLRL = true := by decide +kernel

theorem areaR09LRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLRL boxR09LRLLLLRL).symm.trans geometryR09LRLLLLRL) hit

def boxR09LRLLLLRR : Box := [(69563337894946331,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3767261088295421),(0,5439393586742556),(-4874291633275302,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 3, 7, 10]⟩,.terminal⟩] .done

theorem geometryR09LRLLLLRR : EfficientHigh.check ruleR09LRLLLLRR boxR09LRLLLLRR = true := by decide +kernel

theorem areaR09LRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLLRR boxR09LRLLLLRR).symm.trans geometryR09LRLLLLRR) hit

theorem areaR09LRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLLLR 6 hit with left | right
  · exact areaR09LRLLLLRL p w left
  · exact areaR09LRLLLLRR p w right

theorem areaR09LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLLL 0 hit with left | right
  · exact areaR09LRLLLLL p w left
  · exact areaR09LRLLLLR p w right

def boxR09LRLLLR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-3767261088295421,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09LRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRLLLR : EfficientHigh.check ruleR09LRLLLR boxR09LRLLLR = true := by decide +kernel

theorem areaR09LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLLR boxR09LRLLLR).symm.trans geometryR09LRLLLR) hit

theorem areaR09LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLL 4 hit with left | right
  · exact areaR09LRLLLL p w left
  · exact areaR09LRLLLR p w right

def boxR09LRLLR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09LRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 8, 2, 5, 1, 3, 7, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LRLLR : EfficientHigh.check ruleR09LRLLR boxR09LRLLR = true := by decide +kernel

theorem areaR09LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLR boxR09LRLLR).symm.trans geometryR09LRLLR) hit

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLL 8 hit with left | right
  · exact areaR09LRLLL p w left
  · exact areaR09LRLLR p w right

def boxR09LRLR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 5 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 0 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137700779018215),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (225,1202,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10LRL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10LRLL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(0,5439393586742556),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 8, 2, 12, 1, 3, 7, 10]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)

theorem geometryR10LRLL : EfficientHigh.check ruleR10LRLL boxR10LRLL = true := by decide +kernel

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLL boxR10LRLL).symm.trans geometryR10LRLL) hit

def boxR10LRLR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10LRLRL : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 5, 12, 1, 3, 7, 4, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR10LRLRL : EfficientHigh.check ruleR10LRLRL boxR10LRLRL = true := by decide +kernel

theorem areaR10LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRL boxR10LRLRL).symm.trans geometryR10LRLRL) hit

def boxR10LRLRR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10198862975142293),(-4305441243766195,-3229080932824647),(5439393586742556,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)

theorem geometryR10LRLRR : EfficientHigh.check ruleR10LRLRR boxR10LRLRR = true := by decide +kernel

theorem areaR10LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRR boxR10LRLRR).symm.trans geometryR10LRLRR) hit

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLR 8 hit with left | right
  · exact areaR10LRLRL p w left
  · exact areaR10LRLRR p w right

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 5 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(68384298269608258,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(10198862975142293,10878787173485113),(-4305441243766195,-3229080932824647),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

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

def boxR10R : Box := [(66026219018932111,70742377520284405),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(9518938776799473,10878787173485113),(-3229080932824647,-2152720621883098),(0,10878787173485113),(-8610882487532389,-1137924157559733),(-5439393586742557,0),(-8610882487532389,0)]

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

theorem source_R10 : stationaryView.lookup (225,1202,6,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(20397725950284586,21757574346970226),(-4305441243766195,-2152720621883098),(0,10878787173485113),(-8610882487532389,-3703094521380585),(-5439393586742557,0),(-13469428455646493,-8610882487532389)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨579924194094592,[0, 2, 5, 3, 7]⟩,.terminal⟩,⟨⟨12269778713994496,[0, 2, 5, 3, 4]⟩,.terminal⟩,⟨⟨37341666247715072,[7, 0, 8, 2, 5, 1, 3]⟩,(.cut 0 2 true (.side 0 true) .terminal (.cut 3 5 true (.side 3 true) .terminal .terminal))⟩,⟨⟨21866224882123776,[0, 5, 1, 3, 7]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (225,1256,3,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0225B002
