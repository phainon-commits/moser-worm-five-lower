import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0253B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def boxR00L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 12, 9, 1, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 4, 7, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR01 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def boxR01L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 4, 7]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def boxR01RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,4305441243766194),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(10878787173485113,16318180760227669),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388),(2719696793371278,5439393586742556),(-1076360310941549,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 9, 1, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 9 true) .terminal .terminal) .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR02L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def boxR02LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4, 7, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done)))
def boxR02R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(0,5439393586742556),(-2152720621883098,0)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def boxR03L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def boxR03LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(0,4305441243766194),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 9, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 3, 9, 6, 4, 7]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done
def boxR03R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(0,4305441243766194),(16318180760227669,21757574346970226),(0,8610882487532388),(5439393586742556,10878787173485113),(-2152720621883098,0)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((253,127,0,0),boxR00),((253,127,1,0),boxR01),((253,129,0,0),boxR02),((253,130,0,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 253 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 253 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (253,127,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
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
theorem source_R01 : hybridView.lookup (253,127,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (253,129,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (253,130,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0253B000
