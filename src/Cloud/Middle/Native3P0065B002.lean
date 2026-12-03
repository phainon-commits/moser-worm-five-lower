import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0065B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR00L : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR00RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 2, 1, 3, 4, 0]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR00RRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR00RRR : native3View.lookup (65,444,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,444,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (65,444,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,0),(-17221764975064777,0)]

def boxR01L : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def boxR01LL : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 3, 4, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,2) .done .done) .done))) .done)))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR01RL : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,0)]

def boxR01RRL : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-17221764975064777,-8610882487532389)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 3, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(61310060517579817,66026219018932111),(84890853024341283,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0)]

theorem exactR01RRR : native3View.lookup (65,444,2,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(65,444,2,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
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

theorem source_R01 : hybridView.lookup (65,444,3,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0065B002
