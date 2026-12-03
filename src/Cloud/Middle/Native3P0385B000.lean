import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0385B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 12, 9, 1, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) .done .done)))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (385,73,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 7, 8, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(191004419304767886,198078657056796327),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(191004419304767886,198078657056796327),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

theorem exactR01RLR : native3View.lookup (385,73,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,73,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR01RRL : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(191004419304767886,198078657056796327),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 7, 12, 9, 1, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (385,73,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(56593902016227524,75458536021636699),(198078657056796327,226375608064910089),(191004419304767886,198078657056796327),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 6, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) .done (.branch (1,1) .done .done)))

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (385,83,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (385,210,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(219301370312881648,226375608064910089),(-5439393586742557,0),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 1, 6, 10]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (385,210,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (385,215,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(56593902016227524,61310060517579817),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (385,215,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 12, 9, 1, 5, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))) .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (385,312,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08RLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 10]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR08RLR : native3View.lookup (385,312,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 9, 1, 5, 6, 10, 11]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 4 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (385,312,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09RLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR09RLL : native3View.lookup (385,312,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR09RLR : native3View.lookup (385,312,2,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,2,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 6, 10, 11]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,0) .done .done)))) .done)

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(198078657056796327,212227132560853208),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR09RRR : native3View.lookup (385,312,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (385,312,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 8, 1, 5, 6, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR10RLR : native3View.lookup (385,312,4,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,4,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR10RRL : native3View.lookup (385,312,5,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,5,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR10RRR : native3View.lookup (385,312,6,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,6,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (385,312,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨67765438436218880,[7, 8, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4292155601709056,[0, 7, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR11RLL : native3View.lookup (385,312,7,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,7,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

theorem exactR11RLR : native3View.lookup (385,312,8,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,8,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR11RRL : native3View.lookup (385,312,9,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,9,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,226375608064910089),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-8610882487532389,0)]

theorem exactR11RRR : native3View.lookup (385,312,10,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(385,312,10,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 7 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (385,312,4,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0385B000
