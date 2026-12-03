import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0382B010
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR00LL : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR00LLL : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,3537118876014220),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (382,2256,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2256,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (382,2256,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR01LL : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) (.branch (2,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done)

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,3537118876014219),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (382,2256,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR02L : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨31150687292716288,[8, 3, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26720837280830464,[7, 0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7203495928288512,[7, 0, 8, 2, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6982573536092672,[7, 0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(0,2719696793371278),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 3 true) (.cut 0 4 true (.side 3 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (382,2257,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,8842797190035550),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR03LL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,8842797190035550),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(2719696793371278,3399620991714097),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨56410742219776768,[7, 0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4584862075062016,[7, 0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨11061989743089152,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,8842797190035550),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(3399620991714097,4079545190056917),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def boxR03LRL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,8842797190035550),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(3399620991714097,4079545190056917),(8610882487532388,9149062643003162),(0,679924198342819),(2152720621883097,3229080932824645)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,8842797190035550),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(3399620991714097,4079545190056917),(8610882487532388,9149062643003162),(679924198342819,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨56410742219776768,[7, 0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4584862075062016,[7, 0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨11061989743089152,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 7 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(8842797190035550,10611356628042660),(8159090380113834,8839014578456653),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨56410742219776768,[7, 0, 9, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4584862075062016,[7, 0, 9, 8, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨11061989743089152,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (382,2273,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,14148475504056880),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR04L : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR04LL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR04LRL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,1359848396685639),(0,2152720621883097)]

theorem exactR04LRL : native3View.lookup (382,2283,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2283,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 7 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (382,2283,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,14148475504056880),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 8, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LRL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR05LRL : native3View.lookup (382,2283,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2283,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 7 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(9858900875970883,10198862975142293),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (382,2283,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(2719696793371278,4079545190056917),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨55297893277745664,[7, 0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6622859234893056,[7, 0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨10136841525289216,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,1359848396685639),(2152720621883097,3229080932824645)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨55297893277745664,[7, 0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6622859234893056,[7, 0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨10136841525289216,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(0,1359848396685639),(3229080932824645,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(3537118876014219,4716158501352293),(125567720098504814,126451999817508369),(7074237752028440,10611356628042660),(10198862975142293,10878787173485113),(6996342021120065,7534522176590839),(4079545190056917,5439393586742556),(8610882487532388,9149062643003162),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨55297893277745664,[7, 0, 9, 8, 2, 3, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨6622859234893056,[7, 0, 9, 8, 2, 5, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨10136841525289216,[7, 0, 8, 2, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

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

theorem source_R06 : hybridView.lookup (382,2285,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(3537118876014219,4716158501352293),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR07L : Box := [(3537118876014219,4716158501352293),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR07LL : Box := [(3537118876014219,4716158501352293),(126451999817508369,127336279536511924),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨32445971832418560,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.rotate 8 .terminal)⟩,⟨⟨23261045071419904,[6, 4, 7, 0, 9, 2, 8, 5, 10, 1]⟩,(.cut 2 7 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10880044035705088,[6, 4, 7, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5470533098384384,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(3537118876014219,4716158501352293),(126451999817508369,127336279536511924),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 2 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(3537118876014219,4716158501352293),(126451999817508369,127336279536511924),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(2719696793371278,5439393586742556),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨32445971832418560,[3, 1, 11, 6, 4, 7, 12, 0, 8]⟩,(.rotate 8 .terminal)⟩,⟨⟨23261045071419904,[6, 4, 7, 0, 9, 2, 8, 5, 10, 1]⟩,(.cut 2 7 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 3 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10880044035705088,[6, 4, 7, 0, 9, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5470533098384384,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (382,2287,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (382,2290,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (382,2290,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR08RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR08RLR : native3View.lookup (382,2290,2,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,2,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (382,2290,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR09LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLL : native3View.lookup (382,2290,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR09LLR : native3View.lookup (382,2290,4,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,4,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR09LRL : native3View.lookup (382,2290,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2290,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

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

def boxR09R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(6996342021120065,7534522176590839),(8159090380113834,10878787173485113),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (382,2290,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR10LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LLL : native3View.lookup (382,2291,0,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,0,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR10LLR : native3View.lookup (382,2291,1,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,1,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LRL : native3View.lookup (382,2291,2,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,2,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (382,2291,3,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,3,0),boxR10LRR,exactR10LRR,hit⟩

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

def boxR10R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR10RLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR10RLL : native3View.lookup (382,2291,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

theorem exactR10RLR : native3View.lookup (382,2291,5,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,5,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) (.branch (2,3) .done .done) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

theorem exactR10RRR : native3View.lookup (382,2291,6,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,6,0),boxR10RRR,exactR10RRR,hit⟩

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

theorem source_R10 : hybridView.lookup (382,2291,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,5439393586742556),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

theorem exactR11LLL : native3View.lookup (382,2291,7,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,7,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 2 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR11LRL : native3View.lookup (382,2291,8,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2291,8,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done) .done)

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,3) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(6996342021120065,7534522176590839),(5439393586742556,8159090380113834),(8610882487532388,9149062643003162),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (382,2291,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR12L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨5140665375882240,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨36829998307089920,[6, 4, 7, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨30086930354955776,[6, 4, 7, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)) .done) .done))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR12RL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR12RLL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(8072702332061613,8610882487532388),(9518938776799473,10198862975142293),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨5140665375882240,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨36829998307089920,[6, 4, 7, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨30086930354955776,[6, 4, 7, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10198862975142293),(8072702332061613,8610882487532388),(10198862975142293,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

theorem exactR12RLR : native3View.lookup (382,2357,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2357,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR12RRL : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10198862975142293),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

theorem exactR12RRL : native3View.lookup (382,2357,1,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2357,1,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,1179039625338073),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(10198862975142293,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

theorem exactR12RRR : native3View.lookup (382,2357,2,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2357,2,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (382,2357,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR13L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR13LL : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR13LRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10198862975142293),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

theorem exactR13LRR : native3View.lookup (382,2360,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2360,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 3 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR13RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def boxR13RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(9518938776799473,10198862975142293),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 9, 2, 10, 1]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,6189958033024885),(10198862975142293,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(1359848396685639,2039772595028458),(1614540466412322,2152720621883097)]

theorem exactR13RRR : native3View.lookup (382,2360,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2360,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (382,2360,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(8159090380113834,9518938776799473),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨18952841684808192,[2, 10, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨46716276710440448,[2, 5, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6388475642679296,[2, 10, 1, 11, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def boxR14RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨18952841684808192,[2, 10, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨46716276710440448,[2, 5, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6388475642679296,[2, 10, 1, 11, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def boxR14RRL : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,5305678314021330),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨18952841684808192,[2, 10, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨46716276710440448,[2, 5, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨6388475642679296,[2, 10, 1, 11, 6, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(1179039625338073,2358079250676146),(122030601222490594,123799160660497704),(5305678314021330,7074237752028440),(9518938776799473,10878787173485113),(8072702332061613,8610882487532388),(9518938776799473,10878787173485113),(9687242798473936,10225422953944710),(2039772595028458,2719696793371278),(1614540466412322,2152720621883097)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (382,2362,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (382,2384,0,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(382,2384,0,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,3537118876014220),(4079545190056917,5439393586742556),(7534522176590839,8610882487532388),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (382,2384,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0382B010
