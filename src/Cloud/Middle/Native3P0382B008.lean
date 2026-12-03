import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (382,1600,2,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1600,2,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[1, 6, 4, 0, 2, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,1600,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def boxR01L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨31274774866966784,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18782328341709312,[1, 11, 6, 4, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2354824659905536,[1, 11, 6, 4, 7, 12, 0, 9, 2, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14110642543531008,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5535023625815296,[1, 11, 6, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def boxR01RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,9518938776799473),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨31274774866966784,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18782328341709312,[1, 11, 6, 4, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2354824659905536,[1, 11, 6, 4, 7, 12, 0, 9, 2, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14110642543531008,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5535023625815296,[1, 11, 6, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def boxR01RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR01RRL : native3View.lookup (382,1607,0,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1607,0,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,8610882487532388),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨31274774866966784,[1, 11, 6, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18782328341709312,[1, 11, 6, 4, 7, 0, 9, 8, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2354824659905536,[1, 11, 6, 4, 7, 12, 0, 9, 2, 5]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14110642543531008,[3, 1, 11, 6, 4, 7, 12, 0, 9, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5535023625815296,[1, 11, 6, 4, 12, 0, 9, 2, 5]⟩,(.cut 0 4 true (.side 11 true) .terminal (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,1607,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR02LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLR : native3View.lookup (382,1621,0,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1621,0,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(0,1359848396685639),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02RLR : native3View.lookup (382,1621,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1621,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 5 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] (.branch (1,3) (.branch (0,3) .done .done) .done)

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,1621,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR03LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,0) .done .done)

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(5919981710178516,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (382,1621,2,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1621,2,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨63601707677722368,[8, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨8455886360205568,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(3537118876014219,4716158501352293),(127336279536511924,129104838974519034),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,1621,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,7074237752028440),(113187804032455044,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]

def boxR04RL : Box := [(4716158501352293,7074237752028440),(113187804032455044,116724922908469264),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(4716158501352293,7074237752028440),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(5439393586742556,6799241983428195),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,2152720621883097)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,1676,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨50957117593561600,[11, 6, 4, 7, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237852390133248,[6, 4, 0, 2, 5, 1]⟩,(.rotate 2 .terminal)⟩,⟨⟨14127974599968768,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2734649454264320,[6, 4, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨50957117593561600,[11, 6, 4, 7, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237852390133248,[6, 4, 0, 2, 5, 1]⟩,(.rotate 2 .terminal)⟩,⟨⟨14127974599968768,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2734649454264320,[6, 4, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05LRR : native3View.lookup (382,1703,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1703,0,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨50957117593561600,[11, 6, 4, 7, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237852390133248,[6, 4, 0, 2, 5, 1]⟩,(.rotate 2 .terminal)⟩,⟨⟨14127974599968768,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2734649454264320,[6, 4, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR05RRL : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨50957117593561600,[11, 6, 4, 7, 0, 8, 5, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4237852390133248,[6, 4, 0, 2, 5, 1]⟩,(.rotate 2 .terminal)⟩,⟨⟨14127974599968768,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2734649454264320,[6, 4, 12, 0, 9, 8, 3, 1, 11]⟩,(.cut 0 4 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,3229080932824645)]

theorem exactR05RRR : native3View.lookup (382,1703,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1703,1,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,1703,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def boxR06L : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def boxR06LL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def boxR06RL : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(6458161865649291,7534522176590839),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,8842797190035550),(8159090380113834,9518938776799473),(5381801554707742,6458161865649291),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,2690900777353871)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (382,1768,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR07LRL : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,1834,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,6799241983428195),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

theorem exactR08LLL : native3View.lookup (382,1834,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1834,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

theorem exactR08LLR : native3View.lookup (382,1834,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,1834,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(6458161865649291,7534522176590839),(8159090380113834,10878787173485113),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(3229080932824645,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,1) (.branch (0,0) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,1834,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(5381801554707742,6458161865649291),(10878787173485113,13598483966856391),(6458161865649291,8610882487532388),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 4 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,1961,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨1570775982979072,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67357890157970176,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2613179573975296,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨515748323003392,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10LLR : native3View.lookup (382,2094,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2094,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨1570775982979072,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67357890157970176,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2613179573975296,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨515748323003392,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR10RLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨1570775982979072,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67357890157970176,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2613179573975296,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨515748323003392,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR10RLR : native3View.lookup (382,2094,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2094,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 5 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨1570775982979072,[5, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨67357890157970176,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2613179573975296,[4, 0, 2, 5, 1, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨515748323003392,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (382,2094,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR11LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨50508946642288640,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12369042636925952,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9179604758713344,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨50508946642288640,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12369042636925952,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9179604758713344,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,2095,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨50508946642288640,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12369042636925952,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9179604758713344,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(8610882487532388,9687242798473936),(0,5439393586742556),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨50508946642288640,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12369042636925952,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨9179604758713344,[0, 8, 1, 4, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,2095,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨61462892864565248,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4146349248263936,[10, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨3534934259900928,[8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2913417665197824,[8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR13RLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

theorem exactR13RLL : native3View.lookup (382,2099,0,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2099,0,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨61462892864565248,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4146349248263936,[10, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨3534934259900928,[8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2913417665197824,[8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨61462892864565248,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4146349248263936,[10, 1, 11, 6, 4, 7, 0, 9, 8]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 2 true (.side 4 true) .terminal .terminal) .terminal)⟩,⟨⟨3534934259900928,[8, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2913417665197824,[8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,2099,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(7074237752028440,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14L : Box := [(7074237752028440,9432317002704587),(120262041784483484,123799160660497704),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨70854687776356864,[1, 4, 7, 0, 8, 5]⟩,.terminal⟩,⟨⟨1202906261571072,[1, 4, 7, 0, 2, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14RL : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(0,3537118876014220),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,2719696793371278),(0,2152720621883097)]

def boxR14RRL : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(0,1359848396685639),(0,2152720621883097)]

theorem exactR14RRL : native3View.lookup (382,2112,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2112,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 7 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,2112,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15LL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨38114911032826112,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨33942683005101824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15LRL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨38114911032826112,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨33942683005101824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (382,2124,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2124,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(5439393586742556,8159090380113834),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨38114911032826112,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨33942683005101824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨38114911032826112,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨33942683005101824,[0, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(8610882487532388,9687242798473936),(8159090380113834,10878787173485113),(7534522176590839,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (382,2124,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2124,1,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 3 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,2124,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B008
