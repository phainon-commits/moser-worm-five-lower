import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0013B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR00L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR00RL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (13,467,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01L : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01LL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done .done))

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01RL : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def boxR01RLL : Box := [(0,4716158501352293),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (13,467,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,467,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,4716158501352293),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 1 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,4716158501352293),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-8159090380113836,-6799241983428197),(2152720621883097,4305441243766194),(-5439393586742557,0),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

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

theorem source_R01 : hybridView.lookup (13,467,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02L : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02LL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02LLL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR02LLL : native3View.lookup (13,479,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,479,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨46144214109919232,[4, 0, 9, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25913379928008704,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 3 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR02LRL : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 4 8 true (.side 6 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit)

def boxR02LRR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨46144214109919232,[4, 0, 9, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25913379928008704,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (13,479,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03L : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03LL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03LLL : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

theorem exactR03LLL : native3View.lookup (13,479,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,479,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,2358079250676146),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨46144214109919232,[4, 0, 9, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25913379928008704,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 3 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def boxR03LRL : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,2358079250676146),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨46144214109919232,[4, 0, 9, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25913379928008704,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(-2152720621883098,-1076360310941549)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 10, 1, 6, 7, 8]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (13,479,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR04L : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR04LLL : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR04LLL : native3View.lookup (13,479,2,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,479,2,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,2358079250676146),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨46144214109919232,[4, 0, 9, 3, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨25913379928008704,[4, 0, 9, 2, 3, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,2358079250676146),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 6, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (13,479,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,0),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05LL : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done .done)))

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR05LRL : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨29169024199735808,[3, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨42888569838192128,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]

theorem exactR05LRR : native3View.lookup (13,537,0,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,537,0,0),boxR05LRR,exactR05LRR,hit⟩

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

def boxR05R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨29169024199735808,[3, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨42888569838192128,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (13,537,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,0),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def boxR06L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-5439393586742557),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 7, 12, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done))

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-5439393586742557,0),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨29169024199735808,[3, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨42888569838192128,[4, 0, 2, 3, 10, 1]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (13,537,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨46801907875486208,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7800745114124032,[8, 2, 5, 1, 6, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7786088272805888,[2, 5, 1, 4, 8]⟩,.terminal⟩,⟨⟨6358755220456448,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3310097555055360,[1, 7, 0, 9, 2, 5]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-5439393586742557,0),(8610882487532388,17221764975064777),(-10878787173485114,0),(-2152720621883098,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 4, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (13,545,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR08LRL : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 8]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 10, 1, 6, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (13,576,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 7, 4, 0]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (13,576,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR10LLR : native3View.lookup (13,576,0,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,576,0,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (13,576,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11LL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11LLL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR11LLL : native3View.lookup (13,576,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,576,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

theorem exactR11LLR : native3View.lookup (13,576,2,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,576,2,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 5 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (13,576,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(4716158501352293,9432317002704587),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (13,605,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

theorem exactR13LLR : native3View.lookup (13,605,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(13,605,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 5 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-9518938776799475,-8159090380113836),(-1076360310941549,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (13,605,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RL : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,3) .done .done) .done)) .done)))

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (13,750,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 5, 10, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR15RL : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(14148475504056880,18864634005409174),(99039328528398163,113187804032455044),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (13,750,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0013B001
